# Gauss–Kuzmin symmetry: a Lean-checked proof package

**Project initiated by Mohammed Al-Muqaimi**  
Sultanate of Oman

**Release status:** draft for review; not peer reviewed, not a journal article.

## Proven result

This package contains a technical proof and machine-checking materials for the rarity of nontrivial Gauss–Kuzmin symmetries. For every fixed length $n\ge 4$, the number of exceptional ordered strings with entries from $1$ through $N$ satisfies

```math
B_n(N)\le (n!-2)(2n-1)N^{n-1}.
```

Consequently, the proportions in Conjectures 4 and 6 and Conjecture 5(i) of Singh, Zhang, and Hildebrand (2025) tend to zero. Conjecture 5(ii) is not solved here.

## Source and verification

The source problem and its explicit measure formula appear in S. Singh, Z. Zhang, and A. J. Hildebrand, *An Elementary Characterization of the Gauss–Kuzmin Measure in the Theory of Continued Fractions*, INTEGERS 25 (2025), A89. [Original article](https://math.colgate.edu/~integers/z89/z89.pdf), [DOI](https://doi.org/10.5281/zenodo.17144494), arXiv:2511.01992.

The proof was checked locally in Lean 4.19.0 with mathlib4 v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b). The final run exited successfully, including a run with trust level zero. It formalizes the new mathematical result starting from the explicit probability formula of the original Lemma 2.5; that published measure-integral identity itself was not re-formalized. No independent human peer review or conclusive priority claim is implied.

## Contribution and disclosure

Mohammed Al-Muqaimi initiated and directed the proof-search project and requested its rigorous verification. ChatGPT (OpenAI) proposed the core polynomial proof, drafted the research note, generated the Lean development and testing code, and assisted with the mathematical and computational verification. The package is shared as a transparently labeled AI-assisted technical proof artifact, not as a claim that its mathematical proof was independently devised by the project's human initiator. The original draft note is a working document, not an accepted scholarly publication.

## Files

- `Gauss_Kuzmin_Preprint.pdf` — private working paper for review, originally dated 23 December 2026.
- `Gauss_Kuzmin_Formal_Verification.lean` — formal source.
- `Gauss_Kuzmin_Verification_Report.md` — detailed mathematical and formal verification report.
- `Gauss_Kuzmin_Verification_Package.zip` — source, numerical tests, and check logs.
- `SHA256SUMS.txt` — exact file integrity hashes for the artifacts.

The private timestamp archive is intentionally not included here. The timestamp status must be verified before any public statement that the proof has received a confirmed external timestamp. No publication date or DOI has been assigned at this draft stage.

## Reproduction

Install Lean 4.19.0 with mathlib4 v4.19.0 and execute `lake env lean Gauss_Kuzmin_Formal_Verification.lean` from a suitable mathlib project. Review the definitions and the final theorem statements, as well as all printed axiom lists. See the verification report for technical details.
