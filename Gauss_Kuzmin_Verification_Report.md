# Private mathematical verification report
## Gauss–Kuzmin symmetries — Mohammed Al-Muqaimi

**Date:** 23 December 2026 (Oman)  
**Status:** Private verification supplement; not peer reviewed, not publicly deposited.  
**Preprint audited:** *A Polynomial Proof of the Asymptotic Rarity of Nontrivial Gauss–Kuzmin Symmetries*.  
**Result:** The exact quantitative bound and the three stated limiting assertions were machine-checked successfully, using a second algebraic proof of the key rigidity statement. The previously published explicit Gauss–Kuzmin formula is used as the starting point, not rederived from the measure integral in Lean.

### 1. Scope and source alignment

The original paper is S. Singh, Z. Zhang and A. J. Hildebrand, *An Elementary Characterization of the Gauss–Kuzmin Measure in the Theory of Continued Fractions*, INTEGERS 25 (2025), A89, 1–32, DOI 10.5281/zenodo.17144494, arXiv:2511.01992.

- Original PDF: https://math.colgate.edu/~integers/z89/z89.pdf
- Definition 1.4 and Conjecture 4, p. 7: exceptional ordered tuples exclude the actual tuple and its actual reversal, including when entries repeat.
- Lemma 2.5, equation (2.13), p. 13: for fixed length n, the probability is the absolute base-two logarithm of 1 + (-1)^n/D, with D = (q+p)(q+q').
- Section 6, pp. 26–29: f(N,n) counts exceptional unordered n-element sets, and delta(N,n) = f(N,n)/binomial(N,n).
- Conjecture 5(i), p. 28: delta(N,4) tends to zero. Conjecture 6, p. 29: the same for every fixed n ≥ 4.
- Conjecture 5(ii) asks for a sharper logarithmic growth exponent; it is not proved here.

I manually checked the original definitions, formula, and requested limits against the preprint. Repeated digits are handled by checking that the resulting tuple really differs from the tuple and its reversal, not merely that the index permutation differs.

### 2. Independent mathematical reasoning

For a sequence of variables, put M(x) = [[x,1],[1,0]], and write the matrix product as [[q,r],[p,s]]. The continuant recurrence proves that q is the continuant of the full sequence, p of the suffix, and r of the prefix. Set D = (q+p)(q+r).

The two signs in the published probability expression both give an injective function of D on D > 1 for fixed length. Positivity, exact continued-fraction denominator evaluation, and logarithmic injectivity are all included in the Lean verification.

**An alternative proof of polynomial rigidity, independently of the preprint's homogeneous-component calculation.**

Select two distinct variable labels u,v. Specialize those two variables to zero and every other variable to an indeterminate t. This is a legal specialization of the polynomial; it is not a continued fraction with zero digits.

Write A = [[1,0],[0,0]] and J = [[0,1],[1,0]]. For unmarked positions M(t)=tA+J and for marked positions M(0)=J. The leading matrix coefficient, at degree n−2, is the ordered product that uses A at unmarked positions and J at marked positions. If the two marked positions have i unmarked positions before them, j between them, and k after them, that coefficient is A^i J A^j J A^k. Consequently, the coefficient of t^(2(n−2)) in D is 1 when j=0 and 0 otherwise:

- if j=0, J²=I, and the relevant coefficient in (q+p)(q+r) is 1;
- if j>0, A^j=A; JAJ has only its lower-right entry nonzero, so if i=k=0 the relevant coefficient vanishes, and otherwise multiplication on an outer side by A gives the zero matrix.

Thus D as a polynomial determines exactly which unordered pairs of labels are adjacent. If the order of labels is permuted while D remains the same, every consecutive pair of the permuted order must be a consecutive pair in the initial order. An injective traversal of the path cannot change direction without revisiting a vertex. Its only possibilities are identity and full reversal.

The Lean development checks this specialization argument for general lists, connects it to the multivariate polynomial, and proves rigidity for every permutation, not just tested permutations.

The degree of D is at most 2n. The leading monomial is the square of the product of all n variables, independent of their order. The difference D(x)−D(x_permuted) therefore has degree at most 2n−1. A nontrivial index permutation gives a nonzero difference polynomial by rigidity.

Schwartz–Zippel on the grid {1,...,N} gives at most (2n−1)N^(n−1) zeros per nonzero difference polynomial. Summing over the n!−2 possible nonidentity, nonreversal permutations proves

    B_n(N) ≤ (n!−2)(2n−1)N^(n−1).

Any exceptional unordered n-element subset has at least one exceptional ordering, so f(N,n) ≤ B_n(N). For fixed n, B_n(N)/N^n ≤ C_n/N, and f(N,n)/binomial(N,n) tends to zero. The formal development checks the two epsilon definitions, including an explicit binomial coefficient lower bound for N ≥ 2n. The n=4 case directly gives Conjecture 5(i).

### 3. Formal verification

Toolchain used locally:
- Lean 4.19.0, commit 6caaee842e94.
- mathlib4 version v4.19.0, commit c44e0c8ee63ca166450922a373c7409c5d26b00b.

The complete source is Gauss_Kuzmin_Formal_Verification.lean. The final normal Lean run completed successfully with exit code 0 and no warnings or errors. A second run using the stricter trust setting (`lean -t 0`) also completed with exit code 0 and identical axiom lists. For the final theorems, `#print axioms` reported only the standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, custom proof assumptions, or admitted gaps were used.

| Formal theorem | What it establishes |
|---|---|
| GK.path_rigidity | A range-preserving injective walk with unit steps is identity or reversal |
| GK.two_mark_coefficient | The leading coefficient after two-zero specialization detects adjacency |
| GK.polynomial_rigidity | Polynomial identities under permutations force identity/reversal |
| GK.difference_degree_perm | Degree ≤ 2n−1 for each difference polynomial |
| GK.union_grid_bound | Union of zero sets satisfies the sum of Schwartz–Zippel bounds |
| GK.eval_permuted_D | Exact correspondence of evaluated multivariate polynomial and numerical continuants |
| GK.probabilityFormula_injective | Probability expression is injective in the denominator for fixed parity |
| GK.gauss_kuzmin_ordered_bound | The announced bound for all n≥4 and N≥1 |
| GK.gauss_kuzmin_unordered_bound | Analogous bound for exceptional n-element subsets |
| GK.conjecture4_epsilon | For each ε>0 and fixed n≥4, eventual ordered proportion < ε |
| GK.conjecture6_epsilon | Corresponding unordered proportion < ε |
| GK.conjecture5i_epsilon | The specialization n=4 of Conjecture 6 |

**Formalization boundary:** the published Lemma 2.5 identifying the measure integral with the explicit probability formula is an already-proved external result. The code defines that expression and verifies the new theorem from it; the original measure-theoretic integral identity is not independently formalized in Lean. This is a machine-checked proof of the new mathematical argument relative to that published formula. The original coefficient proof was manually audited and tested; the mechanized proof uses the alternative two-zero specialization above.

For reproduction on another machine: install Lean 4.19.0 and obtain the mathlib4 v4.19.0 checkout. From the mathlib checkout, acquire the compiled dependencies with `lake exe cache get` (or the required imports), then run `lake env lean /path/to/Gauss_Kuzmin_Formal_Verification.lean`. Inspect the exit code and printed axiom lists. The private package includes the actual local check logs.

### 4. Separate exact numerical checks

Two independent sparse polynomial expansions, one by matrix multiplication and one by enumerating disjoint adjacent-edge matchings, were compared for every length 3 through 12. All coefficients agreed; at n=12 there were 28,980 monomials. Every permutation was tested for the full polynomial stabilizer at lengths 3 through 7: exactly two stabilizers in each case.

Exact continued-fraction branch endpoint compositions using rational arithmetic verified the denominator formula and reversal for 10,962 input tuples, including repeated entries. The tests covered (n,N)=(1,6),(2,6),(3,6),(4,6),(5,5),(6,4),(7,3).

A distinct C++ implementation used inverse-Gauss branch compositions beginning at 0 and 1, compared integer denominators, and enumerated all permutations modulo reversal of every subset. The complete published Table 4 rows N=10,20,...,120 were reproduced (8,214,570 subsets at N=120). Further checks matched the first four rows of Table 5 (n=5 through N=40) and the first three rows of Table 6 (n=6 through N=20). In total 8,911,338 subsets were examined across these three enumerations. The supplied Python and C++ source and logs permit replication. These finite calculations corroborate, but do not replace, the universal formal proof.

### 5. Final assessment and limitations

No mathematical flaw was found in the stated bound or its three corollaries. Conjecture 5(ii) is not established. The source literature search using the publicly stated problem did not locate a prior resolution, but does not guarantee novelty or priority over unindexed or unpublished work. This verification is AI-assisted, not an independent human referee report. AI involvement must be disclosed accurately, and the prospective human author should understand and critically review the proof before accepting authorship responsibility. The preprint itself was left unchanged; this supplement records the stronger verification and the alternative argument. Nothing has been submitted to a journal or published on a repository. Await the author's final approval before any publication.

### 6. Local reproducibility data

Preprint PDF SHA-256:
d91c51da598b8a21cceee606cbbadbecc397cdfdc7fb71c36eb78e600807494f

Preprint TeX SHA-256:
bcb25b66ccee807b2cc18488489a8f0db11fabb2d0c81ad5eb0db6b3f6dc4b9f

Formal Lean source SHA-256:
85923b3d623191bb7e6350f793081e38ae38aaf6eac900b58da8e49d379fb9cb
