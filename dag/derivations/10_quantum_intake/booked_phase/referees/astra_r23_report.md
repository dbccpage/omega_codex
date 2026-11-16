### Proved versus imported

**Conditional on successful kernel checking**, the displayed proofs establish the stated Gaussian-integer predicates. I see no local mathematical defect. They do **not** themselves establish a complex-number interpretation or unitarity.

**Imported/unverified here:** compiler correctness, booked evaluation, Gaussian arithmetic and Cauchy–Schwarz equality. I have not compiled the files or audited dependencies. Run `#print axioms` on the exported theorems and fixtures; “Core Lean” alone does not certify the axiom budget.

### Semantics and scope

- **Unit modulus is faithfully encoded, for nonzero maps.** Writing \(M_i=\mathrm{run}(C_i)\),
  \[
  z=(b/a)\frac{(\sqrt2)^{h_2}}{(\sqrt2)^{h_1}}
  \]
  gives \(U_1=zU_2\), and \(|z|^2=1\) is exactly the displayed integer equation. Conversely, given phase equivalence, choose a nonzero corresponding entry and take \(a=M_2[x,y]\), \(b=M_1[x,y]\). These are nonzero Gaussian integers, satisfy the matrix proportionality, and recover the norm equation. This is an **external mathematical argument**, not a theorem shown here. Use a ratio or signed exponent, never truncated natural subtraction.

- **Cubic signs are correct:** an even cubic contribution \(c\) satisfies \(3c\equiv c\pmod4\). Thus concatenating the two cubic lists implements conjugation correctly. Each circuit contributes once; identical-looking terms from independent paths are not accidental double-counting.

- **Nonzero matters for general maps:** zero–zero is ordinarily phase-equivalent but deliberately rejected here. For well-formed circuits over these unitary gates it should be redundant, but that requires a further theorem.

### Cost

`bigCQ_book` proves a **list-length identity**, not runtime. With exhaustive binary booking it gives \(2^{k_1+k_2}\) branch assignments, possibly duplicated or inconsistent—not necessarily that many nonzero branches.

The three distinct overlaps have branch factors
\[
2^{2k_1}+2^{k_1+k_2}+2^{2k_2},
\]
before presentation construction, per-branch AQ evaluation and integer arithmetic. Calling only the middle factor the decision procedure’s cost would be misleading.

### Independent check

No executable random comparison was performed. The listed fixtures agree analytically with standard matrices. A useful differential test compares independently constructed normalised matrices via \(|\operatorname{Tr}(U_1^\dagger U_2)|^2=4^q\), including deliberately equivalent pairs: random pairs alone mostly test rejection.

### Known, speculative, next step

Choi/Hilbert–Schmidt reduction, Cauchy–Schwarz saturation, quadratic-sum evaluation and branching cubic phases are established techniques. The certified integration may be novel; algorithmic novelty is not demonstrated.

**Single most valuable next step:** prove scaled unitarity
\[
M_C^\dagger M_C=2^{h(C)}I.
\]
It yields \(N_C=2^{q+h(C)}\), removes the nonzero and normalisation checks for valid circuits, and replaces both expensive self-overlaps by closed forms—leaving only the cross-overlap.