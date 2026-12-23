import Std.Tactic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic


/-!
A machine-checkable version of the labeled-path step in the Gauss--Kuzmin
argument. No assumption about the polynomial itself is made here.
-/
namespace GK

theorem path_increasing
    (n : Nat) (f : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hstep : ∀ i, i + 1 < n → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1)
    (hfirst : f 1 = f 0 + 1) :
    ∀ i, i + 1 < n → f (i + 1) = f i + 1 := by
  intro i
  induction i with
  | zero => intro _; exact hfirst
  | succ i ih =>
    intro hi
    have hp : f (i+1) = f i + 1 := ih (by omega)
    rcases hstep (i+1) (by omega) with h | h
    · exact h
    · have hh : f i = f (i+1+1) := by omega
      have hbad := hinj i (i+1+1) (by omega) (by omega) hh
      omega

theorem path_decreasing
    (n : Nat) (f : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hstep : ∀ i, i + 1 < n → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1)
    (hfirst : f 0 = f 1 + 1) :
    ∀ i, i + 1 < n → f i = f (i + 1) + 1 := by
  intro i
  induction i with
  | zero => intro _; exact hfirst
  | succ i ih =>
    intro hi
    have hp : f i = f (i+1) + 1 := ih (by omega)
    rcases hstep (i+1) (by omega) with h | h
    · have hh : f i = f (i+1+1) := by omega
      have hbad := hinj i (i+1+1) (by omega) (by omega) hh
      omega
    · exact h

theorem path_rigidity (n : Nat) (f : Nat → Nat) (hn : 2 ≤ n)
    (hrange : ∀ i, i < n → f i < n)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hstep : ∀ i, i + 1 < n → f (i+1) = f i + 1 ∨ f i = f (i+1) + 1) :
    (∀ i, i < n → f i = i) ∨ (∀ i, i < n → f i + i = n - 1) := by
  rcases hstep 0 (by omega) with hfirst | hfirst
  · left
    have hinc := path_increasing n f hinj hstep hfirst
    have hform : ∀ i, i < n → f i = f 0 + i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have hh := hinc i (by omega)
        have hp := ih (by omega)
        omega
    have hlast := hform (n-1) (by omega)
    have hr := hrange (n-1) (by omega)
    have h0 : f 0 = 0 := by omega
    intro i hi
    have hh := hform i hi
    omega
  · right
    have hdec := path_decreasing n f hinj hstep hfirst
    have hform : ∀ i, i < n → f i + i = f 0 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have hh := hdec i (by omega)
        have hp := ih (by omega)
        omega
    have hlast := hform (n-1) (by omega)
    have hr := hrange 0 (by omega)
    have h0 : f 0 = n - 1 := by omega
    intro i hi
    have hh := hform i hi
    omega

#print axioms path_rigidity

end GK


open Finset MvPolynomial
namespace GK

-- A finite family of nonzero polynomials of bounded degree.
-- The proportion of common grid points lying on at least one zero set
-- is bounded by the sum of their individual Schwartz--Zippel bounds.
theorem union_grid_bound {n : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : ι → MvPolynomial (Fin n) ℚ)
    (S : Finset ℚ) (d : ℕ)
    (hne : ∀ i ∈ I, P i ≠ 0)
    (hdeg : ∀ i ∈ I, (P i).totalDegree ≤ d) :
    ((I.biUnion (fun i => (Fintype.piFinset (fun _ : Fin n => S)).filter
      (fun a => MvPolynomial.eval a (P i) = 0))).card : ℚ≥0) /
      (S.card ^ n : ℚ≥0) ≤ (I.card : ℚ≥0) * (d : ℚ≥0) / S.card := by
  classical
  let Z := fun i => (Fintype.piFinset (fun _ : Fin n => S)).filter
    (fun a => MvPolynomial.eval a (P i) = 0)
  change ((I.biUnion Z).card : ℚ≥0) / (S.card ^ n : ℚ≥0) ≤ _
  have hcard : (I.biUnion Z).card ≤ ∑ i ∈ I, (Z i).card :=
    Finset.card_biUnion_le
  calc
    _ ≤ (∑ i ∈ I, ((Z i).card : ℚ≥0)) / (S.card ^ n : ℚ≥0) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = ∑ i ∈ I, ((Z i).card : ℚ≥0) / (S.card ^ n : ℚ≥0) := by
      rw [Finset.sum_div]
    _ ≤ ∑ _i ∈ I, (d : ℚ≥0) / S.card := by
      apply Finset.sum_le_sum
      intro i hi
      apply le_trans (MvPolynomial.schwartz_zippel_totalDegree (hne i hi) S)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hdeg i hi
    _ = _ := by simp [mul_div_assoc]

#print axioms union_grid_bound
end GK


open MvPolynomial
namespace GK
noncomputable section
abbrev MP (n : ℕ) := MvPolynomial (Fin n) ℚ

def K {n : ℕ} : List (Fin n) → MP n
  | [] => 1
  | [a] => X a
  | a::b::l => X a * K (b::l) + K l

def L {n : ℕ} : List (Fin n) → MP n
  | [] => 1
  | a::l => X a * L l

def D {n : ℕ} (l : List (Fin n)) : MP n :=
  (K l + K l.tail) * (K l + K l.dropLast)

theorem K_degree {n : ℕ} (l : List (Fin n)) :
    (K l).totalDegree ≤ l.length := by
  match l with
  | [] => simp [K]
  | [a] => simp [K, totalDegree_X]
  | a::b::l =>
    rw [K]
    have h₁ := K_degree (b::l)
    have h₂ := K_degree l
    apply le_trans (totalDegree_add _ _)
    apply max_le
    · apply le_trans (totalDegree_mul _ _)
      rw [totalDegree_X]
      simp only [List.length_cons] at *
      omega
    · simp only [List.length_cons] at *
      omega

theorem L_degree {n : ℕ} (l : List (Fin n)) :
    (L l).totalDegree ≤ l.length := by
  induction l with
  | nil => simp [L]
  | cons a l ih =>
    rw [L]
    apply le_trans (totalDegree_mul _ _)
    rw [totalDegree_X, List.length_cons]
    omega

theorem K_minus_L_degree {n : ℕ} (l : List (Fin n)) :
    (K l - L l).totalDegree ≤ l.length - 1 := by
  match l with
  | [] => simp [K,L]
  | [a] => simp [K,L]
  | a::b::l =>
    have h₁ := K_minus_L_degree (b::l)
    have h₂ := K_degree l
    have eq : K (a::b::l) - L (a::b::l) =
        X a * (K (b::l) - L (b::l)) + K l := by
      simp only [K, L, mul_sub] -- simplify and rearrange
      abel
    rw [eq]
    apply le_trans (totalDegree_add _ _)
    apply max_le
    · apply le_trans (totalDegree_mul _ _)
      rw [totalDegree_X]
      simp only [List.length_cons] at *
      omega
    · simp only [List.length_cons] at *
      omega

theorem D_remainder_degree {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) :
    (D l - L l * L l).totalDegree ≤ 2*l.length - 1 := by
  have len : 0 < l.length := List.length_pos_iff.mpr hl
  have hq := K_degree l
  have hp := K_degree l.tail
  have hr := K_degree l.dropLast
  rw [List.length_tail] at hp
  rw [List.length_dropLast] at hr
  have hw := L_degree l
  have hrem := K_minus_L_degree l
  have hpl : (K l + K l.tail - L l).totalDegree ≤ l.length-1 := by
    rw [add_sub_right_comm]
    apply le_trans (totalDegree_add _ _)
    exact max_le hrem hp
  have hrl : (K l + K l.dropLast - L l).totalDegree ≤ l.length-1 := by
    rw [add_sub_right_comm]
    apply le_trans (totalDegree_add _ _)
    exact max_le hrem hr
  have hsum : (K l + K l.dropLast).totalDegree ≤ l.length := by
    apply le_trans (totalDegree_add _ _)
    exact max_le hq (hr.trans (Nat.sub_le ..))
  have eq : D l - L l * L l =
      (K l + K l.tail - L l) * (K l + K l.dropLast) +
      L l * (K l + K l.dropLast - L l) := by
    dsimp [D]
    ring
  rw [eq]
  apply le_trans (totalDegree_add _ _)
  apply max_le
  · apply le_trans (totalDegree_mul _ _)
    omega
  · apply le_trans (totalDegree_mul _ _)
    omega

theorem difference_degree {n : ℕ} (l l' : List (Fin n))
    (hl : l ≠ []) (hl' : l' ≠ [])
    (hlen : l.length = l'.length) (hL : L l = L l') :
    (D l - D l').totalDegree ≤ 2*l.length-1 := by
  have h₁ := D_remainder_degree l hl
  have h₂ := D_remainder_degree l' hl'
  rw [← hlen] at h₂
  have eq : D l - D l' = (D l - L l * L l) - (D l' - L l' * L l') := by
    rw [← hL]
    abel
  rw [eq]
  exact (totalDegree_sub _ _).trans (max_le h₁ h₂)

#print axioms difference_degree
end
end GK


/- The second, independent algebraic witness:
   specialize two variables to zero and every other variable to t.
   The coefficient at degree twice the number of t's tells whether
   the two zeros occupy adjacent positions. -/
namespace GK
open Polynomial
noncomputable section

structure Four (R : Type) where
  a : R
  b : R
  c : R
  d : R

def eye {R : Type} [Zero R] [One R] : Four R := ⟨1,0,0,1⟩

def leftA {R : Type} [Zero R] (m : Four R) : Four R :=
  ⟨m.a,m.b,0,0⟩

def leftB {R : Type} (m : Four R) : Four R :=
  ⟨m.c,m.d,m.a,m.b⟩

def leftT (m : Four (Polynomial ℚ)) : Four (Polynomial ℚ) :=
  ⟨Polynomial.X*m.a+m.c,Polynomial.X*m.b+m.d,m.a,m.b⟩

-- true represents a marked zero variable, false represents t.
def weight : List Bool → ℕ
  | [] => 0
  | true::l => weight l
  | false::l => weight l + 1

def wordPoly : List Bool → Four (Polynomial ℚ)
  | [] => eye
  | true::l => leftB (wordPoly l)
  | false::l => leftT (wordPoly l)

def wordLead : List Bool → Four ℚ
  | [] => eye
  | true::l => leftB (wordLead l)
  | false::l => leftA (wordLead l)

def coeffMat (m : Four (Polynomial ℚ)) (k : ℕ) : Four ℚ :=
  ⟨m.a.coeff k,m.b.coeff k,m.c.coeff k,m.d.coeff k⟩

def bounded (m : Four (Polynomial ℚ)) (k : ℕ) : Prop :=
  m.a.natDegree ≤ k ∧ m.b.natDegree ≤ k ∧
  m.c.natDegree ≤ k ∧ m.d.natDegree ≤ k

lemma deg_X_add (p q : Polynomial ℚ) (k : ℕ)
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (Polynomial.X*p+q).natDegree ≤ k+1 := by
  apply natDegree_add_le_of_degree_le
  · have h := natDegree_mul_le (p := (Polynomial.X : Polynomial ℚ)) (q := p)
    rw [natDegree_X] at h
    omega
  · omega

lemma word_bounded (l : List Bool) :
    bounded (wordPoly l) (weight l) := by
  induction l with
  | nil => simp [bounded, wordPoly, eye, weight]
  | cons b l ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih
    cases b
    · simp only [wordPoly, weight, leftT, bounded]
      exact ⟨deg_X_add _ _ _ ha hc, deg_X_add _ _ _ hb hd,
        by omega, by omega⟩
    · simpa [wordPoly, weight, leftB, bounded] using And.intro hc (And.intro hd (And.intro ha hb))

lemma word_coeff (l : List Bool) :
    coeffMat (wordPoly l) (weight l) = wordLead l := by
  induction l with
  | nil => simp [coeffMat, wordPoly, wordLead, eye, weight]
  | cons b l ih =>
    obtain ⟨ha,hb,hc,hd⟩ := word_bounded l
    cases b
    · have hcoeffa : (Polynomial.X*(wordPoly l).a + (wordPoly l).c).coeff (weight l+1) =
          (wordPoly l).a.coeff (weight l) := by
        rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_eq_zero_of_natDegree_lt (show _ < weight l+1 by omega), add_zero]
      have hcoeffb : (Polynomial.X*(wordPoly l).b + (wordPoly l).d).coeff (weight l+1) =
          (wordPoly l).b.coeff (weight l) := by
        rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_eq_zero_of_natDegree_lt (show _ < weight l+1 by omega), add_zero]
      simp only [wordPoly, wordLead, weight, coeffMat, leftT, leftA] at *
      rw [hcoeffa, hcoeffb, coeff_eq_zero_of_natDegree_lt (show _ < weight l+1 by omega),
        coeff_eq_zero_of_natDegree_lt (show _ < weight l+1 by omega)]
      exact congrArg leftA ih
    · exact congrArg leftB ih

def signature (m : Four ℚ) : ℚ := (m.a+m.c)*(m.a+m.b)
def specializedD (l : List Bool) : Polynomial ℚ :=
  let m := wordPoly l
  (m.a+m.c)*(m.a+m.b)

theorem leading_D (l : List Bool) :
    (specializedD l).coeff (weight l + weight l) = signature (wordLead l) := by
  obtain ⟨ha,hb,hc,hd⟩ := word_bounded l
  have h₁ := natDegree_add_le_of_degree_le ha hc
  have h₂ := natDegree_add_le_of_degree_le ha hb
  rw [specializedD, coeff_mul_add_eq_of_natDegree_le h₁ h₂]
  simp only [Polynomial.coeff_add]
  exact congrArg signature (word_coeff l)

lemma repeatFalse_succ (k : ℕ) (l : List Bool) :
    wordLead (List.replicate (k+1) false ++ l) = leftA (wordLead l) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change leftA (wordLead (List.replicate (k+1) false ++ l)) = _
    rw [ih]
    rfl

lemma repeatFalse_final (k : ℕ) :
    wordLead (List.replicate (k+1) false) = leftA eye := by
  simpa [wordLead] using repeatFalse_succ k []

-- All bit words with exactly two marked positions have this form.
def pattern (i j k : ℕ) : List Bool :=
  List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++ List.replicate k false

-- The only information that matters is whether the intervening gap is empty.
theorem two_mark_signature (i j k : ℕ) :
    signature (wordLead (pattern i j k)) = if j = 0 then 1 else 0 := by
  cases i <;> cases j <;> cases k <;>
    simp [pattern, repeatFalse_succ, repeatFalse_final, List.append_assoc, wordLead,
      eye, leftA, leftB, signature]

theorem two_mark_coefficient (i j k : ℕ) :
    (specializedD (pattern i j k)).coeff
      (weight (pattern i j k) + weight (pattern i j k)) =
      if j=0 then 1 else 0 := by
  rw [leading_D, two_mark_signature]

#print axioms two_mark_coefficient
end
end GK

namespace GK
open MvPolynomial Polynomial
noncomputable section

def leftVar {R : Type} [Semiring R] (x : R) (m : Four R) : Four R :=
  ⟨x*m.a+m.c,x*m.b+m.d,m.a,m.b⟩

def polyMatrix {n : ℕ} : List (Fin n) → Four (MP n)
  | [] => eye
  | a::l => leftVar (MvPolynomial.X a) (polyMatrix l)

lemma matrix_a {n : ℕ} (l : List (Fin n)) :
    (polyMatrix l).a = K l := by
  match l with
  | [] => rfl
  | [a] => simp [polyMatrix, leftVar, eye, K]
  | a::b::l =>
    simp only [polyMatrix, leftVar, K]
    -- the displayed expression is just the recurrence
    change MvPolynomial.X a * (polyMatrix (b::l)).a + (polyMatrix l).a = _
    rw [matrix_a (b::l), matrix_a l]

lemma matrix_b {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) :
    (polyMatrix l).b = K l.dropLast := by
  match l with
  | [] => contradiction
  | [a] => simp [polyMatrix, leftVar, eye, K]
  | [a,b] => simp [polyMatrix, leftVar, eye, K]
  | a::b::c::l =>
    change MvPolynomial.X a * (polyMatrix (b::c::l)).b +
      (polyMatrix (c::l)).b = _
    rw [matrix_b (b::c::l) (by simp), matrix_b (c::l) (by simp)]
    -- Make the relation true even for exactly three entries.
    cases l with
    | nil => simp [K]
    | cons d l => simp [K]

lemma matrix_c {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) :
    (polyMatrix l).c = K l.tail := by
  cases l with
  | nil => contradiction
  | cons a l => exact matrix_a l

def mark {n : ℕ} (u v : Fin n) (l : List (Fin n)) : List Bool :=
  l.map (fun a => decide (a = u ∨ a = v))

def spec {n : ℕ} (u v : Fin n) : MP n →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun a => if a = u ∨ a = v then 0 else Polynomial.X)

def mapFour {R S : Type} (f : R → S) (m : Four R) : Four S :=
  ⟨f m.a, f m.b, f m.c, f m.d⟩

lemma specialize_matrix {n : ℕ} (u v : Fin n) (l : List (Fin n)) :
    mapFour (spec u v) (polyMatrix l) = wordPoly (mark u v l) := by
  induction l with
  | nil => simp [mapFour, spec, polyMatrix, wordPoly, mark, eye]
  | cons a l ih =>
    by_cases h : a = u ∨ a = v
    · simp only [polyMatrix, mark, List.map_cons, h, decide_true, wordPoly]
      have hx : spec u v (MvPolynomial.X a) = 0 := by simp [spec,h]
      -- Apply the homomorphism to the four entries of the matrix.
      simp only [mapFour, leftVar, map_add, map_mul, hx, zero_mul, zero_add]
      exact congrArg leftB ih
    · simp only [polyMatrix, mark, List.map_cons, h, decide_false, wordPoly]
      have hx : spec u v (MvPolynomial.X a) = Polynomial.X := by simp [spec,h]
      simp only [mapFour, leftVar, map_add, map_mul, hx]
      simpa only [leftT, mapFour, mark] using congrArg leftT ih

lemma specialize_D {n : ℕ} (u v : Fin n) (l : List (Fin n)) (hl : l ≠ []) :
    spec u v (D l) = specializedD (mark u v l) := by
  have hm := specialize_matrix u v l
  have e : D l = ((polyMatrix l).a+(polyMatrix l).c) *
      ((polyMatrix l).a+(polyMatrix l).b) := by
    rw [matrix_a, matrix_c l hl, matrix_b l hl]
    rfl
  rw [e]
  simp only [map_add, map_mul, specializedD]
  exact congrArg (fun m : Four (Polynomial ℚ) => (m.a+m.c)*(m.a+m.b)) hm

lemma weight_append (l m : List Bool) : weight (l++m) = weight l + weight m := by
  induction l with
  | nil => simp [weight]
  | cons b l ih => cases b <;> simp [weight, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma weight_replicate (k : ℕ) : weight (List.replicate k false) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, weight, ih]

lemma weight_pattern (i j k : ℕ) : weight (pattern i j k) = i+j+k := by
  simp only [pattern, weight_append, weight_replicate, weight]
  omega

lemma length_pattern (i j k : ℕ) : (pattern i j k).length = i+j+k+2 := by
  simp [pattern]; omega

theorem different_gap_polynomial {n : ℕ} (u v : Fin n)
    (l l' : List (Fin n)) (hlen : l.length = l'.length)
    (i k i' j' k' : ℕ)
    (h₁ : mark u v l = pattern i 0 k)
    (h₂ : mark u v l' = pattern i' (j'+1) k') :
    D l ≠ D l' := by
  intro h
  have l₁ : (mark u v l).length = l.length := by simp [mark]
  have l₂ : (mark u v l').length = l'.length := by simp [mark]
  rw [h₁,length_pattern] at l₁
  rw [h₂,length_pattern] at l₂
  have hne : l ≠ [] := by
    intro he; simp [he] at l₁
  have hne' : l' ≠ [] := by
    intro he; simp [he] at l₂
  have he := congrArg (spec u v) h
  rw [specialize_D u v l hne, specialize_D u v l' hne', h₁, h₂] at he
  have w : weight (pattern i 0 k) = weight (pattern i' (j'+1) k') := by
    rw [weight_pattern,weight_pattern]
    omega
  have c₁ := two_mark_coefficient i 0 k
  have c₂ := two_mark_coefficient i' (j'+1) k'
  rw [he,w] at c₁
  rw [c₁] at c₂
  simp at c₂

#print axioms different_gap_polynomial
end
end GK

namespace GK
noncomputable section

lemma pattern_get (i j k t : ℕ) (ht : t < (pattern i j k).length) :
    (pattern i j k)[t] = decide (t = i ∨ t = i+j+1) := by
  simp [pattern, List.getElem_append, List.append_assoc, List.getElem_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

lemma mark_ofFn_pattern {n : ℕ} (f : Fin n → Fin n) (hinj : Function.Injective f)
    (p q : Fin n) (hpq : p.val < q.val) :
    mark (f p) (f q) (List.ofFn f) =
      pattern p.val (q.val-p.val-1) (n-q.val-1) := by
  apply List.ext_getElem
  · simp [mark,length_pattern]
    have hp := p.isLt
    have hq := q.isLt
    omega
  · intro t h₁ h₂
    rw [pattern_get]
    simp only [mark,List.getElem_map,List.getElem_ofFn]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, hinj.eq_iff]
    simp only [Fin.ext_iff,Fin.val_mk]
    have hh : p.val + (q.val-p.val-1) + 1 = q.val := by omega
    rw [hh]

lemma mark_symm {n : ℕ} (u v : Fin n) (l : List (Fin n)) :
    mark u v l = mark v u l := by
  simp [mark,or_comm]

end
end GK

namespace GK
noncomputable section

theorem consecutive_preserved {n : ℕ} (σ : Equiv.Perm (Fin n))
    (heq : D (List.ofFn (fun a : Fin n => a)) = D (List.ofFn σ))
    (i j : Fin n) (hij : i.val+1 = j.val) :
    (σ i).val+1 = (σ j).val ∨ (σ j).val+1 = (σ i).val := by
  by_contra hn
  let a := σ i
  let b := σ j
  have hab : a.val ≠ b.val := by
    intro hh
    have h := σ.injective (Fin.ext hh)
    have h' := congrArg Fin.val h
    omega
  have hlt : i.val < j.val := by omega
  have hp := mark_ofFn_pattern σ σ.injective i j hlt
  have hgap : j.val-i.val-1 = 0 := by omega
  rw [hgap] at hp
  rw [not_or] at hn
  change ¬a.val+1=b.val ∧ ¬b.val+1=a.val at hn
  rcases lt_or_gt_of_ne hab with h | h
  · have hi := mark_ofFn_pattern (fun x : Fin n => x) (fun _ _ h => h) a b h
    have hg : b.val-a.val-1 = b.val-a.val-2+1 := by omega
    rw [hg] at hi
    exact (different_gap_polynomial a b (List.ofFn σ) (List.ofFn (fun x : Fin n => x))
      (by simp) i.val (n-j.val-1) a.val (b.val-a.val-2) (n-b.val-1) hp hi) heq.symm
  · have hi := mark_ofFn_pattern (fun x : Fin n => x) (fun _ _ h => h) b a h
    have hg : a.val-b.val-1 = a.val-b.val-2+1 := by omega
    rw [hg] at hi
    have hp' : mark b a (List.ofFn σ) = pattern i.val 0 (n-j.val-1) := by
      rw [mark_symm b a]
      exact hp
    exact (different_gap_polynomial b a (List.ofFn σ) (List.ofFn (fun x : Fin n => x))
      (by simp) i.val (n-j.val-1) b.val (a.val-b.val-2) (n-a.val-1) hp' hi) heq.symm

theorem polynomial_rigidity {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (heq : D (List.ofFn (fun a : Fin n => a)) = D (List.ofFn σ)) :
    σ = Equiv.refl (Fin n) ∨ σ = Fin.revPerm := by
  let f : ℕ → ℕ := fun i => if h : i<n then (σ ⟨i,h⟩).val else 0
  have hrange : ∀ i, i < n → f i < n := by
    intro i hi
    simp only [f, dif_pos hi]
    exact (σ ⟨i,hi⟩).isLt
  have hinj : ∀ i j, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj eq
    simp only [f, dif_pos hi, dif_pos hj] at eq
    exact congrArg Fin.val (σ.injective (Fin.ext eq))
  have hstep : ∀ i, i+1<n → f (i+1)=f i+1 ∨ f i=f (i+1)+1 := by
    intro i hi
    have hi' : i<n := by omega
    have hh := consecutive_preserved σ heq (⟨i,hi'⟩ : Fin n) (⟨i+1,hi⟩ : Fin n) rfl
    simp only [f, dif_pos hi, dif_pos hi']
    rcases hh with h|h
    · left; exact h.symm
    · right; exact h.symm
  rcases path_rigidity n f hn hrange hinj hstep with h | h
  · left
    ext i
    have hh := h i.val i.isLt
    simpa [f,i.isLt] using hh
  · right
    ext i
    have hh := h i.val i.isLt
    simp only [f,dif_pos i.isLt] at hh
    change (σ i).val + i.val = n-1 at hh
    have hival : i.val < n := i.isLt
    change (σ i).val = (Fin.rev i).val
    rw [Fin.val_rev]
    omega

#print axioms polynomial_rigidity
end
end GK

namespace GK
open MvPolynomial Finset
noncomputable section

lemma L_prod {n : ℕ} (l : List (Fin n)) :
    L l = (l.map MvPolynomial.X).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [L, ih]

lemma lead_permutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    L (List.ofFn (fun a : Fin n => a)) = L (List.ofFn σ) := by
  rw [L_prod,L_prod]
  have hp : (List.ofFn (fun a : Fin n => a)).Perm (List.ofFn σ) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · rw [List.nodup_ofFn]; exact fun _ _ h => h
    · rw [List.nodup_ofFn]; exact σ.injective
    · ext a
      simp only [List.mem_toFinset,List.mem_ofFn]
      exact ⟨fun _ => σ.surjective a, fun _ => ⟨a,rfl⟩⟩
  exact (hp.map MvPolynomial.X).prod_eq

def difference {n : ℕ} (σ : Equiv.Perm (Fin n)) : MP n :=
  D (List.ofFn (fun a : Fin n => a)) - D (List.ofFn σ)

theorem difference_degree_perm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (difference σ).totalDegree ≤ 2*n-1 := by
  have hnon₁ : List.ofFn (fun a : Fin n => a) ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp at hh
    omega
  have hnon₂ : List.ofFn σ ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp at hh
    omega
  simpa [difference] using difference_degree _ _ hnon₁ hnon₂
    (by simp) (lead_permutation σ)

theorem difference_nonzero {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hi : σ ≠ Equiv.refl (Fin n)) (hr : σ ≠ Fin.revPerm) :
    difference σ ≠ 0 := by
  intro he
  change D (List.ofFn (fun a : Fin n => a)) - D (List.ofFn σ) = 0 at he
  rcases polynomial_rigidity hn σ (sub_eq_zero.mp he) with h | h
  · exact hi h
  · exact hr h

def nontrivialPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  ((Finset.univ.erase (Equiv.refl (Fin n))).erase Fin.revPerm)

lemma rev_ne_refl {n : ℕ} (hn : 2 ≤ n) : (Fin.revPerm : Equiv.Perm (Fin n)) ≠ Equiv.refl (Fin n) := by
  intro h
  let z : Fin n := ⟨0, by omega⟩
  have hh := congrArg (fun σ : Equiv.Perm (Fin n) => (σ z).val) h
  change (Fin.rev z).val = z.val at hh
  rw [Fin.val_rev] at hh
  simp [z] at hh
  omega

lemma card_nontrivial {n : ℕ} (hn : 2 ≤ n) :
    (nontrivialPerms n).card = n.factorial-2 := by
  unfold nontrivialPerms
  rw [Finset.card_erase_of_mem (by simp [rev_ne_refl hn]),
      Finset.card_erase_of_mem (by simp), Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  omega

-- Exceptional ordered tuples, using the exact denominator polynomial.
-- The actual digit permutation, rather than just its indexing permutation,
-- must differ from both the original and reversed tuples.
def exceptional {n : ℕ} (S : Finset ℚ) : Finset (Fin n → ℚ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => S)).filter
    (fun a => ∃ σ : Equiv.Perm (Fin n),
      (fun i => a (σ i)) ≠ a ∧
      (fun i => a (σ i)) ≠ (fun i => a (Fin.rev i)) ∧
      MvPolynomial.eval a (D (List.ofFn (fun i : Fin n => i))) =
      MvPolynomial.eval a (D (List.ofFn σ)))

theorem exceptional_bound {n : ℕ} (hn : 2 ≤ n) (S : Finset ℚ) :
    ((exceptional (n:=n) S).card : ℚ≥0) / (S.card^n : ℚ≥0) ≤
      ((n.factorial-2 : ℕ) : ℚ≥0) * ((2*n-1 : ℕ) : ℚ≥0) / S.card := by
  classical
  let I := nontrivialPerms n
  let Z := fun σ : Equiv.Perm (Fin n) =>
    (Fintype.piFinset (fun _ : Fin n => S)).filter
      (fun a => MvPolynomial.eval a (difference σ) = 0)
  have hsub : exceptional (n:=n) S ⊆ I.biUnion Z := by
    intro a ha
    simp only [exceptional, Finset.mem_filter] at ha
    obtain ⟨ha,σ,h₁,h₂,he⟩ := ha
    apply Finset.mem_biUnion.mpr
    refine ⟨σ, ?_, ?_⟩
    · have hi : σ ≠ Equiv.refl (Fin n) := by
        intro h; subst σ; exact h₁ rfl
      have hr : σ ≠ Fin.revPerm := by
        intro h; subst σ; exact h₂ rfl
      simp [I,nontrivialPerms,hi,hr]
    · apply Finset.mem_filter.mpr
      refine ⟨ha,?_⟩
      simp [difference,map_sub,he]
  have hne : ∀ σ ∈ I, difference σ ≠ 0 := by
    intro σ h
    have h' : σ ≠ Fin.revPerm ∧ σ ≠ Equiv.refl (Fin n) := by
      simpa [I,nontrivialPerms] using h
    exact difference_nonzero hn σ h'.2 h'.1
  have hdeg : ∀ σ ∈ I, (difference σ).totalDegree ≤ 2*n-1 := by
    intro σ _
    exact difference_degree_perm hn σ
  calc
    _ ≤ ((I.biUnion Z).card : ℚ≥0) / (S.card^n : ℚ≥0) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ (I.card : ℚ≥0) * ((2*n-1 : ℕ) : ℚ≥0) / S.card :=
      union_grid_bound I difference S (2*n-1) hne hdeg
    _ = _ := by rw [show I.card = n.factorial-2 from card_nontrivial hn]

#print axioms exceptional_bound
end
end GK

namespace GK
open Finset MvPolynomial
noncomputable section

-- Exact integer-count form of the normalized Schwartz--Zippel bound.
theorem exceptional_count_bound {n : ℕ} (hn : 2 ≤ n) (S : Finset ℚ)
    (hS : S.Nonempty) :
    (exceptional (n:=n) S).card ≤ (n.factorial-2)*(2*n-1)*S.card^(n-1) := by
  have hs₀ : 0 < S.card := Finset.card_pos.mpr hS
  have hs : 0 < (S.card : ℚ≥0) := by exact_mod_cast hs₀
  have h := exceptional_bound hn S
  have h' := (div_le_div_iff₀ (pow_pos hs n) hs).mp h
  have hp : (S.card : ℚ≥0)^n = (S.card : ℚ≥0)^(n-1)*(S.card : ℚ≥0) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp] at h'
  have hh : ((exceptional (n:=n) S).card : ℚ≥0) ≤
      ((n.factorial-2 : ℕ) : ℚ≥0)*((2*n-1 : ℕ) : ℚ≥0)*(S.card : ℚ≥0)^(n-1) := by
    apply (mul_le_mul_iff_of_pos_right hs).mp
    simpa only [mul_assoc] using h'
  exact_mod_cast hh

-- The set interpretation in Conjectures 5(i) and 6:
-- an unordered n-element set is exceptional if an exceptional ordering
-- has exactly this set of entries.
def exceptionalSets {n : ℕ} (S : Finset ℚ) : Finset (Finset ℚ) := by
  classical
  exact (S.powersetCard n).filter (fun t =>
    ∃ a ∈ exceptional (n:=n) S, Finset.univ.image a = t)

theorem exceptional_sets_le {n : ℕ} (S : Finset ℚ) :
    (exceptionalSets (n:=n) S).card ≤ (exceptional (n:=n) S).card := by
  classical
  apply le_trans _ (Finset.card_image_le (f := fun a : Fin n → ℚ => Finset.univ.image a))
  apply Finset.card_le_card
  intro t ht
  simp only [exceptionalSets, Finset.mem_filter] at ht
  obtain ⟨_, a, ha, h⟩ := ht
  exact Finset.mem_image.mpr ⟨a, ha, h⟩

theorem exceptional_sets_count_bound {n : ℕ} (hn : 2 ≤ n) (S : Finset ℚ)
    (hS : S.Nonempty) :
    (exceptionalSets (n:=n) S).card ≤ (n.factorial-2)*(2*n-1)*S.card^(n-1) :=
  (exceptional_sets_le (n:=n) S).trans (exceptional_count_bound hn S hS)

-- Evaluation commutes with the continuant recurrence. This ties the
-- formal polynomial to the exact denominator in the published measure formula.
def numericalK : List ℚ → ℚ
  | [] => 1
  | [a] => a
  | a::b::l => a * numericalK (b::l) + numericalK l

def numericalD (l : List ℚ) : ℚ :=
  (numericalK l + numericalK l.tail) *
  (numericalK l + numericalK l.dropLast)

theorem eval_K {n : ℕ} (a : Fin n → ℚ) (l : List (Fin n)) :
    MvPolynomial.eval a (K l) = numericalK (l.map a) := by
  match l with
  | [] => simp [K,numericalK]
  | [i] => simp [K,numericalK]
  | i::j::l =>
    simp only [K,List.map_cons,numericalK,map_add,map_mul,eval_X]
    change a i * MvPolynomial.eval a (K (j::l)) + MvPolynomial.eval a (K l) =
      a i * numericalK ((j::l).map a) + numericalK (l.map a)
    rw [eval_K a (j::l),eval_K a l]

theorem eval_D {n : ℕ} (a : Fin n → ℚ) (l : List (Fin n)) :
    MvPolynomial.eval a (D l) = numericalD (l.map a) := by
  simp [D,numericalD,eval_K,List.map_tail,List.map_dropLast]

theorem eval_permuted_D {n : ℕ} (a : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval a (D (List.ofFn σ)) = numericalD (List.ofFn (fun i => a (σ i))) := by
  rw [eval_D]
  simp [List.map_ofFn,Function.comp_def]

#print axioms exceptional_count_bound
#print axioms exceptional_sets_count_bound
#print axioms eval_permuted_D
end
end GK


namespace GK
noncomputable section

lemma numericalK_ge_one (l : List ℚ) (h : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ numericalK l := by
  match l with
  | [] => simp [numericalK]
  | [a] => simpa [numericalK] using h a (by simp)
  | a::b::l =>
    have ha : 1 ≤ a := h a (by simp)
    have h₁ : 1 ≤ numericalK (b::l) :=
      numericalK_ge_one (b::l) (fun x hx => h x (by simp [hx]))
    have h₂ : 1 ≤ numericalK l :=
      numericalK_ge_one l (fun x hx => h x (by simp [hx]))
    rw [numericalK]
    have hm := one_le_mul_of_one_le_of_one_le ha h₁
    linarith

theorem numericalD_gt_one (l : List ℚ) (h : ∀ x ∈ l, 1 ≤ x) :
    1 < numericalD l := by
  have hq := numericalK_ge_one l h
  have hp := numericalK_ge_one l.tail (fun x hx => h x (List.mem_of_mem_tail hx))
  have hr := numericalK_ge_one l.dropLast (fun x hx => h x (List.mem_of_mem_dropLast hx))
  unfold numericalD
  have h₁ : (2:ℚ) ≤ numericalK l + numericalK l.tail := by linarith
  have h₂ : (2:ℚ) ≤ numericalK l + numericalK l.dropLast := by linarith
  nlinarith [mul_nonneg (show 0 ≤ numericalK l + numericalK l.tail - 2 by linarith)
    (show 0 ≤ numericalK l + numericalK l.dropLast - 2 by linarith)]

-- The published Lemma 2.5 gives this expression with b selecting parity
-- (true = even, false = odd), and d = the denominator of that lemma.
-- No claim is made to formalize the integral defining the original measure.
def probabilityFormula (b : Bool) (d : ℝ) : ℝ :=
  |Real.log (1 + (if b then 1 else -1) / d)| / Real.log 2

theorem probabilityFormula_injective (b : Bool) {d e : ℝ}
    (hd : 1 < d) (he : 1 < e)
    (h : probabilityFormula b d = probabilityFormula b e) : d=e := by
  have hd₀ : 0 < d := by linarith
  have he₀ : 0 < e := by linarith
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  by_cases hb : b = true
  · subst b
    have hd' : 1 < 1+1/d := by have := one_div_pos.mpr hd₀; linarith
    have he' : 1 < 1+1/e := by have := one_div_pos.mpr he₀; linarith
    simp only [probabilityFormula,if_true,abs_of_pos (Real.log_pos hd'),abs_of_pos (Real.log_pos he')] at h
    have hh := (div_left_inj' hlog).mp h
    have hr := Real.log_injOn_pos (show 1+1/d ∈ Set.Ioi (0:ℝ) from lt_trans zero_lt_one hd')
      (show 1+1/e ∈ Set.Ioi (0:ℝ) from lt_trans zero_lt_one he') hh
    field_simp at hr
    nlinarith
  · have hb' : b = false := by cases b <;> simp_all
    subst b
    have hd' : 0 < 1-1/d := by
      have : 1/d < 1 := (div_lt_iff₀ hd₀).mpr (by linarith)
      linarith
    have he' : 0 < 1-1/e := by
      have : 1/e < 1 := (div_lt_iff₀ he₀).mpr (by linarith)
      linarith
    have hd'' : 1-1/d < 1 := by have := one_div_pos.mpr hd₀; linarith
    have he'' : 1-1/e < 1 := by have := one_div_pos.mpr he₀; linarith
    simp only [probabilityFormula,Bool.false_eq_true,if_false,neg_div,← sub_eq_add_neg,
      abs_of_neg (Real.log_neg hd' hd''),abs_of_neg (Real.log_neg he' he'')] at h
    have hh := neg_injective h
    have hlogs : Real.log (1-1/d) = Real.log (1-1/e) := (div_left_inj' hlog).mp hh
    have hr := Real.log_injOn_pos hd' he' hlogs
    field_simp at hr
    nlinarith

-- It suffices to supply the already published probability formula.
-- The new algebraic equality is then logically forced by equality of measure.
theorem probability_equality_implies_D {n : ℕ} (a : Fin n → ℚ)
    (σ : Equiv.Perm (Fin n)) (hpos : ∀ i, 1 ≤ a i) (b : Bool)
    (h : probabilityFormula b (numericalD (List.ofFn a)) =
      probabilityFormula b (numericalD (List.ofFn (fun i => a (σ i))))) :
    MvPolynomial.eval a (D (List.ofFn (fun i : Fin n => i))) =
      MvPolynomial.eval a (D (List.ofFn σ)) := by
  have hd : 1 < numericalD (List.ofFn a) :=
    numericalD_gt_one _ (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact hpos i)
  have he : 1 < numericalD (List.ofFn (fun i => a (σ i))) :=
    numericalD_gt_one _ (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact hpos (σ i))
  have hh := probabilityFormula_injective b (by exact_mod_cast hd) (by exact_mod_cast he) h
  rw [eval_D,eval_permuted_D]
  simp only [List.map_ofFn,Function.comp_def]
  exact_mod_cast hh

#print axioms numericalD_gt_one
#print axioms probabilityFormula_injective
#print axioms probability_equality_implies_D
end
end GK

namespace GK
open Finset
noncomputable section

-- A direct statement in terms of the published probability formula,
-- with its parity fixed by the length of the continued fraction.
def formulaExceptional {n : ℕ} (S : Finset ℚ) : Finset (Fin n → ℚ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => S)).filter
    (fun a => ∃ σ : Equiv.Perm (Fin n),
      (fun i => a (σ i)) ≠ a ∧
      (fun i => a (σ i)) ≠ (fun i => a (Fin.rev i)) ∧
      probabilityFormula (decide (n%2=0)) (numericalD (List.ofFn a)) =
      probabilityFormula (decide (n%2=0)) (numericalD (List.ofFn (fun i => a (σ i)))))

theorem formula_exceptional_subset {n : ℕ} (S : Finset ℚ)
    (hS : ∀ x ∈ S, 1 ≤ x) :
    formulaExceptional (n:=n) S ⊆ exceptional (n:=n) S := by
  classical
  intro a ha
  simp only [formulaExceptional, Finset.mem_filter] at ha
  obtain ⟨ha,σ,h₁,h₂,hp⟩ := ha
  have hpos : ∀ i, 1 ≤ a i := fun i => hS _ (Fintype.mem_piFinset.mp ha i)
  simp only [exceptional,Finset.mem_filter]
  exact ⟨ha,σ,h₁,h₂,probability_equality_implies_D a σ hpos _ hp⟩

-- This is the claimed quantitative theorem, stated with the published
-- probability formula instead of re-formalizing the original integral.
theorem probability_count_bound {n : ℕ} (hn : 2 ≤ n) (S : Finset ℚ)
    (hS : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ x) :
    (formulaExceptional (n:=n) S).card ≤
      (n.factorial-2)*(2*n-1)*S.card^(n-1) :=
  (Finset.card_le_card (formula_exceptional_subset (n:=n) S hpos)).trans
    (exceptional_count_bound hn S hS)

def formulaExceptionalSets {n : ℕ} (S : Finset ℚ) : Finset (Finset ℚ) := by
  classical
  exact (S.powersetCard n).filter
    (fun t => ∃ a ∈ formulaExceptional (n:=n) S, Finset.univ.image a = t)

theorem probability_sets_count_bound {n : ℕ} (hn : 2 ≤ n) (S : Finset ℚ)
    (hS : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ x) :
    (formulaExceptionalSets (n:=n) S).card ≤
      (n.factorial-2)*(2*n-1)*S.card^(n-1) := by
  classical
  apply le_trans _ (exceptional_sets_count_bound hn S hS)
  apply Finset.card_le_card
  intro t ht
  simp only [formulaExceptionalSets,Finset.mem_filter] at ht
  obtain ⟨ht,a,ha,he⟩ := ht
  simp only [exceptionalSets,Finset.mem_filter]
  exact ⟨ht,a,formula_exceptional_subset S hpos ha,he⟩

#print axioms probability_count_bound
#print axioms probability_sets_count_bound
end
end GK

namespace GK
open Finset
noncomputable section

-- The finite positive integer grid from the original conjectures,
-- embedded in the rational field for polynomial evaluation.
def digitGrid (N : ℕ) : Finset ℚ :=
  (Finset.range N).image (fun i : ℕ => (i : ℚ) + 1)

lemma digitGrid_card (N : ℕ) : (digitGrid N).card = N := by
  unfold digitGrid
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => (i : ℚ)+1) from by
    intro a b h
    have hh : (a : ℚ) = (b : ℚ) := add_right_cancel h
    exact_mod_cast hh), Finset.card_range]

lemma digitGrid_nonempty (N : ℕ) (hN : 0 < N) : (digitGrid N).Nonempty :=
  Finset.card_pos.mp (by rw [digitGrid_card]; exact hN)

lemma digitGrid_positive (N : ℕ) : ∀ x ∈ digitGrid N, 1 ≤ x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have h : 0 ≤ (i : ℚ) := by positivity
  linarith

-- The exact bound announced in the preprint: every N≥1 and fixed n≥4.
theorem gauss_kuzmin_ordered_bound (n N : ℕ) (hn : 4 ≤ n) (hN : 0 < N) :
    (formulaExceptional (n:=n) (digitGrid N)).card ≤
      (n.factorial-2)*(2*n-1)*N^(n-1) := by
  simpa only [digitGrid_card] using probability_count_bound (n:=n) (by omega : 2 ≤ n)
    (digitGrid N) (digitGrid_nonempty N hN) (digitGrid_positive N)

theorem gauss_kuzmin_unordered_bound (n N : ℕ) (hn : 4 ≤ n) (hN : 0 < N) :
    (formulaExceptionalSets (n:=n) (digitGrid N)).card ≤
      (n.factorial-2)*(2*n-1)*N^(n-1) := by
  simpa only [digitGrid_card] using probability_sets_count_bound (n:=n) (by omega : 2 ≤ n)
    (digitGrid N) (digitGrid_nonempty N hN) (digitGrid_positive N)

#print axioms gauss_kuzmin_ordered_bound
#print axioms gauss_kuzmin_unordered_bound
end
end GK

namespace GK
open Finset
noncomputable section

lemma ratio_bound_of_count (n N C b : ℕ) (hn : 1 ≤ n) (hN : 0 < N)
    (hb : b ≤ C*N^(n-1)) :
    (b : ℝ)/(N : ℝ)^n ≤ (C : ℝ)/N := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hp : (N:ℝ)^n = (N:ℝ)^(n-1)*(N:ℝ) := by
    rw [← pow_succ]; congr 1; omega
  have hb' : (b:ℝ) ≤ (C:ℝ)*(N:ℝ)^(n-1) := by exact_mod_cast hb
  calc
    _ ≤ (C:ℝ)*(N:ℝ)^(n-1)/(N:ℝ)^n :=
      div_le_div_of_nonneg_right hb' (by positivity)
    _ = _ := by
      rw [hp]
      field_simp [mul_assoc]

lemma inv_nat_small (C : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → 0 < N ∧ C/(N:ℝ) < ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (C/ε)
  refine ⟨M+1,fun N hN => ⟨by omega,?_⟩⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm : (M:ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
  have hh := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hM hm)
  apply (div_lt_iff₀ hn).mpr
  simpa [mul_comm] using hh

-- The epsilon definition of convergence to zero, Conjecture 4.
theorem conjecture4_epsilon (n : ℕ) (hn : 4 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ((formulaExceptional (n:=n) (digitGrid N)).card : ℝ)/(N:ℝ)^n < ε := by
  intro ε hε
  let C := (n.factorial-2)*(2*n-1)
  obtain ⟨M,hM⟩ := inv_nat_small (C:ℝ) ε hε
  refine ⟨M,fun N hN => ?_⟩
  obtain ⟨hNp,hsmall⟩ := hM N hN
  have hb := gauss_kuzmin_ordered_bound n N hn hNp
  exact (ratio_bound_of_count n N C _ (by omega) hNp hb).trans_lt hsmall

lemma choose_lower (n N : ℕ) (hN : 2*n ≤ N) :
    N^n ≤ (2^n*n.factorial)*N.choose n := by
  calc
    N^n ≤ (2*(N+1-n))^n := Nat.pow_le_pow_left (by omega) _
    _ = 2^n*(N+1-n)^n := mul_pow _ _ _
    _ ≤ 2^n*N.descFactorial n := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N n)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc]

lemma unordered_ratio_le (n N C b : ℕ) (hn : 1 ≤ n) (hN : 2*n ≤ N)
    (hb : b ≤ C*N^(n-1)) :
    (b:ℝ)/(N.choose n : ℝ) ≤ ((2^n*n.factorial*C : ℕ) : ℝ)/(N:ℝ) := by
  have hnN : n ≤ N := by omega
  have hNp : 0 < N := by omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hNp
  have hc : 0 < (N.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hnN
  have hcl : (N:ℝ)^n ≤ ((2^n*n.factorial : ℕ) : ℝ)*(N.choose n : ℝ) := by
    exact_mod_cast choose_lower n N hN
  have h₁ : (b:ℝ)/(N.choose n : ℝ) ≤
      ((2^n*n.factorial : ℕ) : ℝ)*(b:ℝ)/(N:ℝ)^n := by
    apply (div_le_div_iff₀ hc (pow_pos hNr n)).mpr
    calc
      _ ≤ (b:ℝ)*(((2^n*n.factorial : ℕ) : ℝ)*(N.choose n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcl (by positivity)
      _ = _ := by ring
  have h₂ := ratio_bound_of_count n N C b hn hNp hb
  calc
    _ ≤ ((2^n*n.factorial : ℕ) : ℝ)*(b:ℝ)/(N:ℝ)^n := h₁
    _ = ((2^n*n.factorial : ℕ) : ℝ)*((b:ℝ)/(N:ℝ)^n) := by ring
    _ ≤ ((2^n*n.factorial : ℕ) : ℝ)*((C:ℝ)/(N:ℝ)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by push_cast; ring

-- The epsilon definition of convergence to zero, Conjecture 6.
theorem conjecture6_epsilon (n : ℕ) (hn : 4 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ((formulaExceptionalSets (n:=n) (digitGrid N)).card : ℝ)/(N.choose n : ℝ) < ε := by
  intro ε hε
  let C := (n.factorial-2)*(2*n-1)
  let A := 2^n*n.factorial*C
  obtain ⟨M,hM⟩ := inv_nat_small (A:ℝ) ε hε
  refine ⟨max M (2*n),fun N hN => ?_⟩
  have hNM : M ≤ N := (le_max_left _ _).trans hN
  have hNn : 2*n ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hNp,hsmall⟩ := hM N hNM
  have hb := gauss_kuzmin_unordered_bound n N hn hNp
  exact (unordered_ratio_le n N C _ (by omega) hNn hb).trans_lt hsmall

-- Conjecture 5(i) is precisely the n=4 special case.
theorem conjecture5i_epsilon :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ((formulaExceptionalSets (n:=4) (digitGrid N)).card : ℝ)/(N.choose 4 : ℝ) < ε :=
  conjecture6_epsilon 4 (by norm_num)

#print axioms conjecture4_epsilon
#print axioms conjecture6_epsilon
#print axioms conjecture5i_epsilon
end
end GK
