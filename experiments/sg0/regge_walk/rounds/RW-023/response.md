## RW-023 — Covariance beyond the stabilizer and rank-deficient augmentation

Let \(D\in\mathbb Z^{m\times r}\), \(C\in\mathbb Z^{m\times k}\), and write
\[
\operatorname{col}_{\mathbb Z}[D\mid C]=D\mathbb Z^r+C\mathbb Z^k\subseteq \mathbb Z^m,
\qquad
\operatorname{Coker}[D\mid C]=\mathbb Z^m/\operatorname{col}_{\mathbb Z}[D\mid C].
\]

### 1. Paired covariance and the failure of changing appended columns alone

#### Paired covariance

**Claim (PROVED).** For every \(U\in \mathrm{GL}_m(\mathbb Z)\),
\[
\operatorname{Coker}[D\mid C]\cong \operatorname{Coker}[UD\mid UC].
\]

Indeed, let \(L=D\mathbb Z^r+C\mathbb Z^k\). Then
\[
\operatorname{col}[UD\mid UC]
=UD\mathbb Z^r+UC\mathbb Z^k=U(L).
\]
Multiplication by \(U\) induces a well-defined map
\[
\mathbb Z^m/L\longrightarrow \mathbb Z^m/U(L),\qquad x+L\longmapsto Ux+U(L).
\]
Because \(U\) is an automorphism of \(\mathbb Z^m\), this map is a group isomorphism, with inverse induced by \(U^{-1}\). No saturation, full rank, or stabilizer condition on \(L\) is required. The pairing is essential: both the base columns and appended columns must be transformed together.

#### Counterexample to replacing only appended columns

Take the three-row base
\[
D=\begin{pmatrix}1&0\\0&2\\0&0\end{pmatrix},
\]
with columns \(d_1=(1,0,0)^T\), \(d_2=(0,2,0)^T\). Thus
\[
L=\operatorname{col}_{\mathbb Z}(D)=\{(a,2b,0)^T:a,b\in\mathbb Z\}.
\]
Let
\[
U=\begin{pmatrix}1&0&0\\0&1&0\\1&0&1\end{pmatrix},
\qquad
\det U=1,
\qquad
U^{-1}=\begin{pmatrix}1&0&0\\0&1&0\\-1&0&1\end{pmatrix}.
\]
Now
\[
Ue_1=(1,0,1)^T\notin L
\]
because its third coordinate is nonzero. Hence \(L\) is not \(U\)-stable.

Let the local appended column be \(c=e_1=(1,0,0)^T\). This is only the appended column of this round, not any historical seven-break coefficient.

First,
\[
[D\mid c]=[d_1\mid d_2\mid e_1]
=\begin{pmatrix}1&0&1\\0&2&0\\0&0&0\end{pmatrix}
\]
has rank \(2\), determinantal divisors \(\Delta_1=1,\Delta_2=2\), SNF \((1,2)\), and therefore
\[
\operatorname{Coker}[D\mid c]\cong \mathbb Z\oplus \mathbb Z/2\mathbb Z.
\]
Its free rank is \(1\).

On the other hand,
\[
U^{-1}c=U^{-1}e_1=(1,0,-1)^T,
\]
so
\[
[D\mid U^{-1}c]
=\begin{pmatrix}1&0&1\\0&2&0\\0&0&-1\end{pmatrix}.
\]
Its determinant is \(-2\). It has \(\Delta_1=1\), and the minor using rows \(1,3\) and columns \(1,3\) is
\[
\det\begin{pmatrix}1&1\\0&-1\end{pmatrix}=-1,
\]
so \(\Delta_2=1\), while \(\Delta_3=2\). Thus its SNF is \((1,1,2)\), and
\[
\operatorname{Coker}[D\mid U^{-1}c]\cong \mathbb Z/2\mathbb Z,
\]
with free rank \(0\).

Therefore replacing appended columns alone by \(U^{-1}\) need not preserve even the free rank:
\[
\boxed{
\operatorname{Coker}[D\mid c]\cong\mathbb Z\oplus\mathbb Z/2\mathbb Z
\quad\not\cong\quad
\operatorname{Coker}[D\mid U^{-1}c]\cong\mathbb Z/2\mathbb Z.
}
\]
By contrast, paired covariance gives, with \(Uc=Ue_1=(1,0,1)^T\),
\[
[UD\mid Uc]
=
\begin{pmatrix}
1&0&1\\
0&2&0\\
1&0&1
\end{pmatrix},
\]
whose SNF is again \((1,2)\) with rank \(2\), hence cokernel \(\mathbb Z\oplus\mathbb Z/2\mathbb Z\), as required. A sufficient condition for preserving the cokernel under changing appended columns by \(U^{-1}\) is that \(L\) be \(U\)-stable; this example shows that the condition cannot simply be omitted.

### 2. Rank-deficient augmented-base audit

Use again
\[
D=\begin{pmatrix}1&0\\0&2\\0&0\end{pmatrix},
\]
now appending explicit columns
\[
a=\begin{pmatrix}0\\0\\2\end{pmatrix},\qquad
b=\begin{pmatrix}0\\2\\3\end{pmatrix},\qquad
d=\begin{pmatrix}0\\1\\0\end{pmatrix}.
\]
These names are local and are deliberately not \(c_1,\dots,c_8\).

For an integer matrix, \(\Delta_k\) denotes the gcd of all \(k\times k\) minors, with \(\Delta_0=1\); the nonzero SNF entries are \(s_i=\Delta_i/\Delta_{i-1}\) up to rank. For a matrix of rank \(r\) and \(m\) rows, the cokernel has free rank \(m-r\).

| Matrix | Rank | Determinantal divisors | Nonzero SNF | Free rank | Torsion |
|---|---:|---|---|---:|---|
| \(D\) | 2 | \((\Delta_1,\Delta_2)=(1,2)\) | \((1,2)\) | 1 | \(\mathbb Z/2\) |
| \([D\mid a,b]\) | 3 | \((1,1,2)\) | \((1,1,2)\) | 0 | \(\mathbb Z/2\) |
| \([D\mid a,b,d]\) | 3 | \((1,1,1)\) | \((1,1,1)\) | 0 | trivial |

Exact checks:

- For \(D\), the entry gcd is \(1\) and the only possible nonzero \(2\times2\) minor is \(\det\mathrm{diag}(1,2)=2\). Hence \(\mathbb Z^3/L\cong\mathbb Z\oplus\mathbb Z/2\).

- For \([D\mid a,b]\), in the last two coordinates the added vectors are \((0,2)\) and \((2,3)\). The relevant \(2\times2\) minors associated with \(d_1\) are \(2,3\), so \(\Delta_2=1\). With \(d_1\), the three \(3\times3\) determinants from pairs among \(d_2=(2,0),a=(0,2),b=(2,3)\) have absolute values
  \[
  4,\quad 6,\quad 4,
  \]
  whose gcd is \(2\). Thus \((\Delta_1,\Delta_2,\Delta_3)=(1,1,2)\), SNF \((1,1,2)\), rank \(3\), cokernel \(\mathbb Z/2\).

- For \([D\mid a,b,d]\), the additional vector \(d=(1,0)\) in the last two coordinates introduces pair determinants \(2\) and \(3\) with \(a\) and \(b\). Together with the previous minors, their gcd is \(1\). Hence \(\Delta_1=\Delta_2=\Delta_3=1\), SNF \((1,1,1)\), and the quotient is trivial.

Thus appending two columns removes the free summand but leaves \(\mathbb Z/2\); appending the third column kills the residual torsion. The result is governed by the combined column subgroup, not by the base SNF alone.

### 3. Historical conditional results and unresolved items

- RW-021 S1/S2 remain conditional. The lost historical definitions of \(M\) and its coefficient conventions are neither recovered nor invented here.
- The \(h=2\) strict failure is retained separately from the occurrence-parity question; it does not imply anything about that unresolved parity condition.
- The historical \(c_1,\dots,c_8\), occurrence/sign/modulus data, and the exact seven-break value \(E\) remain **UNRESOLVED**. No table has been invented.
- No \(3\)-cell is introduced: no concrete \(H_2/H_1\) fusion has been witnessed.

### 4. R1/R2 classification and certification

The paired covariance result is a proof about existing presentations; the non-stabilizer example is a refutation of an overbroad substitution; the determinantal-divisor computation is an exact certification audit. These are recorded separately from R1/R2. They do not create a new engine structure, nor do they remove an obstruction in the engine's constructive sense. Thus:

\[
\texttt{move\_class}=\texttt{neither},
\]
as a certification/refutation move. Whether certification/refutation should count as an additional rule remains a scope-limited question, not a universal conclusion.

```json
{
  "round": "RW-023",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "paired ambient covariance of augmented presentations",
    "single-appended-column inverse substitution failure",
    "rank-deficient augmented determinantal-divisor audit"
  ],
  "claims": [
    {
      "id": "RW23-C1",
      "status": "PROVED",
      "text": "For D in Z^{m x r}, C in Z^{m x k}, and U in GL_m(Z), there is a group isomorphism Z^m/(col D + col C) -> Z^m/(col UD + col UC) induced by multiplication by U. No rank or stabilizer condition is needed."
    },
    {
      "id": "RW23-C2",
      "status": "CHECKED",
      "text": "With D=[[1,0],[0,2],[0,0]] and U=[[1,0,0],[0,1,0],[1,0,1]], det U=1 and Ue1=(1,0,1) is not in col(D), so col(D) is not U-stable."
    },
    {
      "id": "RW23-C3",
      "status": "CHECKED",
      "text": "For c=e1, Coker[D|c] has SNF (1,2), free rank 1, and is Z plus Z/2; Coker[D|U^{-1}c] has SNF (1,1,2), free rank 0, and is Z/2. Thus single-column replacement by U^{-1} need not preserve the cokernel."
    },
    {
      "id": "RW23-C4",
      "status": "CHECKED",
      "text": "The base D=[[1,0],[0,2],[0,0]] has (Delta1,Delta2)=(1,2), rank 2, free cokernel rank 1, and torsion Z/2."
    },
    {
      "id": "RW23-C5",
      "status": "CHECKED",
      "text": "Appending a=(0,0,2)^T and b=(0,2,3)^T gives (Delta1,Delta2,Delta3)=(1,1,2), SNF (1,1,2), rank 3, free rank 0, torsion Z/2."
    },
    {
      "id": "RW23-C6",
      "status": "CHECKED",
      "text": "Appending also d=(0,1,0)^T gives (Delta1,Delta2,Delta3)=(1,1,1), SNF (1,1,1), rank 3, free rank 0, and trivial torsion."
    },
    {
      "id": "RW23-C7",
      "status": "UNRESOLVED",
      "text": "RW-021 S1/S2 remain conditional; the historical M and its coefficient definitions remain unrecovered and have not been invented."
    },
    {
      "id": "RW23-C8",
      "status": "CHECKED",
      "text": "The h=2 strict failure is kept separate from the occurrence-parity question; the latter remains unresolved."
    },
    {
      "id": "RW23-C9",
      "status": "UNRESOLVED",
      "text": "Historical c1 through c8, their occurrence/sign/modulus data, and the exact seven-break E remain unresolved; no replacement table was invented."
    },
    {
      "id": "RW23-C10",
      "status": "CHECKED",
      "text": "No 3-cell was introduced because no concrete H2/H1 fusion was witnessed."
    },
    {
      "id": "RW23-C11",
      "status": "CHECKED",
      "text": "This round is classified as neither under R1/R2; proof, counterexample, and exact SNF certification are recorded separately from obstruction removal and structure construction."
    }
  ],
  "countermodels": [
    "Take D=[[1,0],[0,2],[0,0]], c=(1,0,0)^T, and U=[[1,0,0],[0,1,0],[1,0,1]]. Then col(D) is not U-stable, while Coker[D|c]=Z+Z/2 and Coker[D|U^{-1}c]=Z/2. This refutes unconditional replacement of appended columns alone by U^{-1}."
  ],
  "operads": [
    {
      "name": "RankDeficientAugmentedSubgroupAudit",
      "scope": "Finite integer matrices with possible rank deficiency, finitely many appended columns, and exact cokernel computation via determinantal divisors or SNF; paired ambient coordinate changes use U in GL_m(Z).",
      "evidence": "RW-023 exact two- and three-column augmentation of a three-row rank-two base, recovering free rank and torsion changes.",
      "open_obligations": "More than three appended columns, arbitrary non-diagonal rank-deficient bases, exact criteria for subgroup equality versus abstract cokernel isomorphism without stabilizer, and non-unimodular presentation changes if ever needed."
    }
  ],
  "antibodies": [
    {
      "name": "Paired-Ambient-Basis-Not-Single-Appended-Inverse",
      "scope": "Augmented integer presentations [D|C] under U in GL_m(Z), especially when col(D) is not U-stable.",
      "evidence": "RW-023 counterexample with D as above, c=e1, yielding Z+Z/2 versus Z/2 under U^{-1} c only, while paired [UD|Uc] preserves the cokernel.",
      "open_obligations": "Characterize exactly when L+Zc and L+Z(U^{-1}c) generate the same subgroup or merely isomorphic cokernels, and extend the criterion to multiple appended columns."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round consists of a proof of paired covariance, a refutation of an overbroad single-column substitution, and exact deterministic SNF checks. These are certification/refutation operations, not structure construction or engine-obstruction removal.",
  "ledger_line": "RW-023 [neither]: paired [D|C]->[UD|UC] proved; non-stable U: [D|e1]=Z+Z2 vs [D|U^-1e1]=Z2; rank-def D audit at 0/2/3 appended cols; RW-021 conditional; c1..c8/E and parity unresolved; no 3-cell.",
  "open_obligations": [
    "Keep RW-021 S1/S2 conditional and do not recover or invent the lost historical M or its coefficient conventions.",
    "Keep historical c1 through c8 and the exact seven-break E unresolved; supply actual occurrence/sign/modulus data before evaluating them.",
    "Keep the h=2 strict failure separate from the unresolved occurrence-parity condition.",
    "Do not introduce a 3-cell without a concretely witnessed H2/H1 fusion.",
    "Characterize exactly when replacing appended columns by U^{-1} preserves the generated subgroup or only the abstract cokernel type without U-stability of col(D), including multiple appended columns.",
    "Extend rank-deficient augmented-SNF audits to arbitrary non-diagonal bases and more than three appended columns."
  ],
  "next_prompt": "ROUND RW-024: COKERNEL EQUALITY WITHOUT STABILIZER AND MORE-THAN-THREE-COLUMN AUDIT. (1) Let D be m x r, L=col_Z(D), c in Z^m, and U in GL_m(Z). Prove that L+Z c = L+Z U^{-1}c iff, in G=Z^m/L, the class [U^{-1}c] belongs to Z[c] and [c] belongs to Z[U^{-1}c]. Distinguish subgroup equality from mere abstract isomorphism of quotients; give explicit finite-rank examples of equality and inequality, and if possible an isomorphic-but-inequal pair. (2) For C with two appended columns under a non-stabilizing U, state the exact generated-subgroup equality criterion and confirm contrast with the always-valid paired covariance [D|C] -> [UD|UC]. (3) Choose an explicit 4-row non-diagonal rank-deficient integer D and append 2, 3, and 4 explicit columns cumulatively; compute exact determinantal divisors, SNF, free rank, and torsion for each stage. Test when outcomes are determined by the base SNF alone versus combined residues. (4) Keep RW-021 S1/S2 conditional; recover or invent no M; keep h=2 strict failure separate from unresolved occurrence parity. Keep historical c1..c8 and seven-break E UNRESOLVED; invent no table; introduce no 3-cell absent witnessed H2/H1 fusion. Report certification/refutation separately from R1/R2 and give move_class."
}
```