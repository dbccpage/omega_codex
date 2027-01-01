## RW-022: Invariance and presentation-change audit

### 1. Unimodular left change on \(\operatorname{diag}(1,2,6)\)

Let
\[
D=\operatorname{diag}(1,2,6),\qquad
U_1=
\begin{pmatrix}
1&0&0\\
0&1&0\\
0&3&1
\end{pmatrix},\qquad \det U_1=1 ,
\]
acting on column vectors by \(U_1(x,y,z)^{T}=(x,y,3y+z)^{T}\), so
\[
U_1^{-1}=
\begin{pmatrix}
1&0&0\\
0&1&0\\
0&-3&1
\end{pmatrix}.
\]
Let \(L=\operatorname{col}(D)\). Since
\[
U_1e_1=e_1,\qquad U_1(2e_2)=(0,2,6)^T=2e_2+6e_3,\qquad U_1(6e_3)=6e_3,
\]
and \(\det U_1=1\), we have \(U_1L=L\).

Take appended columns
\[
c_1=\begin{pmatrix}0\\1\\1\end{pmatrix},\qquad
c_2=\begin{pmatrix}0\\0\\2\end{pmatrix},\qquad
C=[c_1\ c_2].
\]
Applying the requested inverse transformation gives
\[
c_1'=U_1^{-1}c_1=\begin{pmatrix}0\\1\\-2\end{pmatrix},\qquad
c_2'=U_1^{-1}c_2=\begin{pmatrix}0\\0\\2\end{pmatrix}.
\]
Thus the two augmented presentations are
\[
A=[D\mid c_1\ c_2]
=
\begin{pmatrix}
1&0&0&0&0\\
0&2&0&1&0\\
0&0&6&1&2
\end{pmatrix},
\]
\[
A'=[D\mid c_1'\ c_2']
=
\begin{pmatrix}
1&0&0&0&0\\
0&2&0&1&0\\
0&0&6&-2&2
\end{pmatrix}.
\]

Because \(U_1^{-1}\) is unimodular and \(U_1^{-1}L=L\), multiplication by \(U_1\) induces an isomorphism
\[
\mathbb Z^3/(L+\langle c_1',c_2'\rangle)
\cong
\mathbb Z^3/(U_1L+\langle c_1,c_2\rangle)
=
\mathbb Z^3/(L+\langle c_1,c_2\rangle).
\]
So the cokernel must be unchanged. This is the stabilized form of the general covariance rule: ordinary left multiplication sends \([D\mid C]\) to \([U_1D\mid U_1C]\); here \(U_1L=L\) permits one to return the base columns to \(D\) while retaining the inverse-transformed appended columns.

For \(A\), the first nonzero determinantal divisors are
\[
\Delta_1=1,\qquad \Delta_2=1.
\]
Indeed, the entry \(1\) gives \(\Delta_1=1\), and the minor using the first base column and \(c_1\) gives \(1\) for \(\Delta_2\). Since the first column is \(e_1\), the nonzero \(3\times3\) minors reduce, up to sign, to the \(2\times2\) minors of the columns
\[
\binom20,\ \binom06,\ \binom11,\ \binom02.
\]
Those minors are
\[
12,\ 2,\ 4,\ -6,\ 0,\ 2,
\]
so
\[
\Delta_3=\gcd(12,2,4,-6,0,2)=2.
\]
Hence
\[
\operatorname{SNF}(A)=\operatorname{diag}(1,1,2),
\qquad
\mathbb Z^3/\operatorname{col}(A)\cong\mathbb Z_2.
\]

For \(A'\), the residual columns are
\[
\binom20,\ \binom06,\ \binom1{-2},\ \binom02.
\]
Their \(2\times2\) minors are
\[
12,\ -4,\ 4,\ -6,\ 0,\ 2,
\]
so again
\[
(\Delta_1,\Delta_2,\Delta_3)=(1,1,2),
\qquad
\operatorname{SNF}(A')=\operatorname{diag}(1,1,2),
\qquad
\mathbb Z^3/\operatorname{col}(A')\cong\mathbb Z_2.
\]
The raw residue subgroups in \(\mathbb Z_2\times\mathbb Z_6\) differ, but the induced automorphism \(U_1\) carries one quotient to the other; the cokernel is unchanged.

---

### 2. Raw \(\operatorname{diag}(2,3,6)\) versus its SNF coordinates

Let
\[
D_0=\operatorname{diag}(2,3,6).
\]
It is not in Smith form since \(2\nmid 3\). Explicit unimodular matrices with determinants \(1\) are
\[
U_0=
\begin{pmatrix}
-1&1&0\\
-3&2&0\\
0&0&1
\end{pmatrix},
\qquad
V_0=
\begin{pmatrix}
1&-3&0\\
1&-2&0\\
0&0&1
\end{pmatrix}.
\]
Direct multiplication gives
\[
U_0D_0V_0
=
\operatorname{diag}(1,6,6).
\]
For appended columns \(C\), the correct transformed presentation is
\[
[\,U_0D_0V_0\mid U_0C\,].
\]
The left factor \(U_0\) acts on ambient column coordinates and therefore transforms appended columns; the right factor \(V_0\) only changes the generators of the base sublattice and is not applied to appended columns.

Append first the two columns
\[
C_2=[e_1,e_2].
\]
For \(A_2=[D_0\mid e_1\ e_2]\),
\[
\Delta_1=1,\qquad \Delta_2=1,
\]
because \(e_1,e_2\) give a \(2\times2\) minor \(1\). The generated lattice is
\[
\langle 2e_1,3e_2,6e_3,e_1,e_2\rangle
=\langle e_1,e_2,6e_3\rangle,
\]
of index \(6\), so \(\Delta_3=6\). Thus
\[
(\Delta_1,\Delta_2,\Delta_3)=(1,1,6),
\qquad
\operatorname{SNF}(A_2)=\operatorname{diag}(1,1,6),
\qquad
\operatorname{coker}(A_2)\cong\mathbb Z_6.
\]

Now add a third column \(c_3=2e_3\). For
\[
A_3=[D_0\mid e_1\ e_2\ 2e_3],
\]
the generated lattice is \(\langle e_1,e_2,2e_3\rangle\), of index \(2\). Hence
\[
(\Delta_1,\Delta_2,\Delta_3)=(1,1,2),
\qquad
\operatorname{SNF}(A_3)=\operatorname{diag}(1,1,2),
\qquad
\operatorname{coker}(A_3)\cong\mathbb Z_2.
\]

In raw coordinates, the quotient by \(D_0\mathbb Z^3\) is
\[
\mathbb Z_2\oplus\mathbb Z_3\oplus\mathbb Z_6,
\]
and the appended residues are
\[
e_1\mapsto(1,0,0),\quad
e_2\mapsto(0,1,0),\quad
2e_3\mapsto(0,0,2).
\]
These are valid coordinates in a direct-product presentation, but they are not invariant-factor coordinates, because \(2\nmid3\). One must still form the quotient and compute its invariant factors.

Under \(U_0\), these appended columns become
\[
U_0e_1=(-1,-3,0)^T,\qquad
U_0e_2=(1,2,0)^T,\qquad
U_02e_3=(0,0,2)^T.
\]
After dropping the trivial modulus-\(1\) coordinate and reducing modulo \(6\), they are
\[
(3,0),\qquad (2,0),\qquad (0,2)
\quad\text{in }\mathbb Z_6\times\mathbb Z_6.
\]
The first two residues both lie in one \(\mathbb Z_6\) coordinate and generate the full subgroup because
\[
\gcd(3,2,6)=1;
\]
the third leaves \(\mathbb Z_6/\langle 2\rangle\cong\mathbb Z_2\). This exactly reproduces the augmented SNF results above. It also shows why the raw entries modulo \((2,3,6)\) cannot be treated coordinate-by-coordinate as already being invariant-factor coordinates: the Chinese-remainder combination of the raw \(\mathbb Z_2\) and \(\mathbb Z_3\) components appears as the single residue classes \(3\) and \(2\) in the transformed \(\mathbb Z_6\) coordinate.

---

### 3. Conditional RW-021 thresholds at \(h=2\)

RW-021 S1/S2 remain **conditional**: the lost historical definitions and the value and scope of \(M\) are not recovered, and no actual coefficient/occurrence table is invented.

At \(h=2\), under the conditional S2 threshold recorded in RW-020/RW-021—namely \(h\ge3\) for the eight-term configuration \(q=(1,2,2)\), equivalently failure of the strict inequality \(h>\max q_i\) when equality holds—the strict clause is recorded as **failed**. This strict failure is distinct from the occurrence-parity condition. Since occurrence and sign data are absent, the mod-\(2\) occurrence-parity condition remains **UNRESOLVED**, not failed.

### 4. Unresolved records and classification

The values \(c_1,\ldots,c_8\), the occurrence/sign table, and the exact seven-break quantity \(E\) remain UNRESOLVED. No table is invented. No formal \(3\)-cell is introduced, since no concrete \(H_2/H_1\) fusion has been witnessed.

This round consists of an isomorphism verification and exact finite SNF/counter-coordinate audit using existing integer-linear-algebra structure. It removes no witnessed obstruction and constructs no new structural lift. Certification/refutation is therefore recorded separately from R1/R2 and the move class is `neither`; this limited audit does not establish a universal additional rule.

```json
{
  "round": "RW-022",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "stabilized ambient automorphism",
    "augmented-cokernel presentation invariance",
    "raw-versus-SNF residue audit",
    "certification/refutation outside R1/R2"
  ],
  "claims": [
    {
      "id": "RW-022-C1",
      "status": "PROVED",
      "text": "Let D=diag(1,2,6) and U1=[[1,0,0],[0,1,0],[0,3,1]]. Then det U1=1 and U1(col(D))=col(D). Therefore replacing appended columns C by U1^{-1}C leaves the cokernel isomorphic, via multiplication by U1."
    },
    {
      "id": "RW-022-C2",
      "status": "CHECKED",
      "text": "For C=[(0,1,1)^T,(0,0,2)^T], both [D|C] and [D|U1^{-1}C] have determinantal divisors (1,1,2), SNF diag(1,1,2), and cokernel Z_2. Exact 3x3-minor gcds are gcd(12,2,4,-6,0,2)=2 and gcd(12,-4,4,-6,0,2)=2."
    },
    {
      "id": "RW-022-C3",
      "status": "PROVED",
      "text": "With U0=[[-1,1,0],[-3,2,0],[0,0,1]] and V0=[[1,-3,0],[1,-2,0],[0,0,1]], det U0=det V0=1 and U0 diag(2,3,6) V0=diag(1,6,6); appended columns transform by U0 only."
    },
    {
      "id": "RW-022-C4",
      "status": "CHECKED",
      "text": "For D0=diag(2,3,6), appending e1,e2 gives determinantal divisors (1,1,6), SNF diag(1,1,6), cokernel Z_6; adding 2e3 gives (1,1,2), SNF diag(1,1,2), cokernel Z_2."
    },
    {
      "id": "RW-022-C5",
      "status": "PROVED",
      "text": "Raw residues modulo (2,3,6) are coordinates in Z_2+Z_3+Z_6, not invariant-factor coordinates. In SNF coordinates (1,6,6), U0(e1),U0(e2),U0(2e3) reduce to (3,0),(2,0),(0,2) in Z_6^2; gcd(3,2,6)=1 kills the first cyclic factor while 2 leaves Z_2 in the second."
    },
    {
      "id": "RW-022-C6",
      "status": "CHECKED",
      "text": "Conditional only on the RW-020/RW-021 recorded S2 convention, h=2 fails the strict threshold h>=3 for q=(1,2,2), equivalently strict h>max(q_i) fails at equality. No recovery of the lost M or historical coefficient definitions is claimed."
    },
    {
      "id": "RW-022-C7",
      "status": "UNRESOLVED",
      "text": "The mod-2 occurrence-parity condition remains unresolved because the occurrence, sign, and modulus table is absent; it is distinct from the checked strict h=2 failure."
    },
    {
      "id": "RW-022-C8",
      "status": "UNRESOLVED",
      "text": "c1 through c8 and the exact seven-break E remain unresolved; no table or historical coefficient values were invented."
    },
    {
      "id": "RW-022-C9",
      "status": "CHECKED",
      "text": "No formal 3-cell was introduced and no H2/H1 fusion was witnessed in this round."
    }
  ],
  "countermodels": [
    "diag(2,3,6) is a concrete countermodel to treating a diagonal list or raw coordinate residues as invariant-factor coordinates: its SNF is diag(1,6,6), and appended e1,e2 behave in transformed coordinates as residues 3 and 2 in one Z_6 coordinate."
  ],
  "operads": [
    {
      "name": "AugmentedCokernelPresentationInvariance",
      "scope": "Finite-rank free abelian presentations [D|C] with finitely many appended columns, compared by left GL_m(Z), right generator changes of D, and ambient automorphisms stabilizing col(D); invariant factors obtained from determinantal divisors or SNF.",
      "evidence": "RW-022: U1 stabilizes col(diag(1,2,6)) and both [D|C] and [D|U1^{-1}C] have determinantal divisors (1,1,2); explicit U0,V0 transform diag(2,3,6) to diag(1,6,6), with augmented cokernels Z_6 and Z_2 confirmed in both presentations.",
      "open_obligations": "Test general non-stabilizing left changes in the paired form [UD|UC], rank-deficient bases and free parts, non-diagonal bases, and more than three appended columns."
    }
  ],
  "antibodies": [
    {
      "name": "RawDiagonalResidues-Not-InvariantFactorCoordinates",
      "scope": "Diagonal integer bases not in divisibility-chain form, such as diag(2,3,6), or other non-SNF ambient coordinates with appended columns.",
      "evidence": "diag(2,3,6) has SNF diag(1,6,6). Appended e1,e2 have raw residues (1,0,0),(0,1,0) modulo (2,3,6) but U0-residues 3,2 in a single Z_6 coordinate, with gcd(3,2,6)=1; augmented SNFs are (1,1,6) for two columns and (1,1,2) after adding 2e3.",
      "open_obligations": "Extend audit to non-diagonal and rank-deficient bases, and keep the left ambient transformation on appended columns distinct from right generator changes of the base columns."
    }
  ],
  "move_class": "neither",
  "move_class_note": "This round verifies presentation invariance and audits/refutes a coordinate misreading using already available integer SNF structure. It neither removes an obstruction nor constructs a structure; certification/refutation is recorded separately and does not establish a universal non-R1/R2 rule.",
  "ledger_line": "RW-022 [neither]: U1 stabilizes diag(1,2,6); Δ=(1,1,2) for [D|C] and [D|U1^-1 C], cokernel Z2. diag(2,3,6) SNF (1,6,6); 2/3 cols give Δ=(1,1,6)/(1,1,2). Raw residues not invariant coords. h=2 strict fail; parity/c/E unresolved.",
  "open_obligations": [
    "Test general non-stabilizing ambient changes using the paired covariance [D|C] -> [UD|UC] and give a concrete failure counterexample for [D|U^{-1}C] when U does not stabilize col(D).",
    "Extend augmented-SNF audits to rank-deficient and non-diagonal bases, free parts, and more than three appended columns.",
    "Keep RW-021 S1/S2 conditional and do not claim recovery of the lost historical M or coefficient definitions.",
    "Occurrence-parity condition remains unresolved until an occurrence/sign/modulus table is supplied.",
    "Keep c1 through c8 and the exact seven-break E unresolved in this transcript.",
    "Do not introduce a 3-cell without a concretely witnessed H2/H1 fusion.",
    "Determine whether certification/refutation remains a genuine non-R1/R2 operation beyond this limited finite audit."
  ],
  "next_prompt": "ROUND RW-023: COVARIANCE BEYOND THE STABILIZER AND RANK-DEFICIENT AUGMENTATION. (1) State and prove the paired covariance rule [D|C] -> [U D|U C] for U in GL_m(Z). Then provide a 3-row integer base D and explicit appended column c and explicit unimodular U such that col(D) is NOT U-stable, and compute the cokernels of [D|U^{-1}c] and [D|c] to show explicitly that replacing appended columns alone by U^{-1} need not preserve the cokernel. (2) Audit one rank-deficient base, for example D=[[1,0],[0,2],[0,0]] as three ambient coordinates generated by (1,0,0),(0,2,0), append two and then three explicit columns, and compute exact determinantal divisors, SNF, free rank, and torsion. (3) Keep RW-021 S1/S2 conditional and do not recover or invent M; keep h=2 strict failure separate from the unresolved occurrence-parity condition. (4) Keep c1..c8 and seven-break E UNRESOLVED; invent no table; introduce no 3-cell without witnessed H2/H1 fusion. Report exact numbers, JSON claims, at most one operad and one antibody, and classify certification/refutation separately from R1/R2."
}
```