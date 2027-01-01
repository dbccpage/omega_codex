## RW-025 — Multi-column residue subgroups and base-SNF insufficiency

Write \(D\in M_{m,n}(\mathbb Z)\), \(L=\operatorname{col}_{\mathbb Z}(D)\), \(G=\mathbb Z^m/L\), and let \(\pi:\mathbb Z^m\to G\) be the quotient map. For an appended matrix \(C=[c_1,\dots,c_k]\in M_{m,k}(\mathbb Z)\), define
\[
S(C)=\langle \pi(c_1),\dots,\pi(c_k)\rangle_{\mathbb Z}\le G.
\]
Then, as abelian groups,
\[
\operatorname{coker}[D\mid C]\cong G/S(C).
\]

### 1. Exact multi-column membership criterion

Let \(U\in \mathrm{GL}_m(\mathbb Z)\). Then
\[
L+\operatorname{col}(C)=L+\operatorname{col}(U^{-1}C)
\quad\Longleftrightarrow\quad
S(C)=S(U^{-1}C).
\]
This is equivalent to the following two finite integer solvability conditions: there exist
\[
X\in M_{n,k}(\mathbb Z),\quad Y\in M_{k,k}(\mathbb Z),
\]
and
\[
X'\in M_{n,k}(\mathbb Z),\quad Y'\in M_{k,k}(\mathbb Z)
\]
such that
\[
U^{-1}C=DX+CY,\qquad C=DX'+U^{-1}C\,Y'. \tag{1}
\]
Indeed, the left equation says every column of \(U^{-1}C\) lies in \(L+\operatorname{col}(C)\); the right equation gives the reverse inclusion. Equivalently, for each \(j\),
\[
\pi(U^{-1}c_j)\in S(C), \qquad \pi(c_j)\in S(U^{-1}C).
\]
If the quotient is finite or, more generally, if one first knows \(S'\subseteq S\) and equal subgroup order/rank data, the reverse inclusion may be replaced by the corresponding index/order equality; otherwise both inclusions are required.

If \(UL=L\), then \(U\) induces \(\bar U\in \mathrm{Aut}(G)\), and
\[
S(U^{-1}C)=\bar U^{-1}S(C).
\]
Consequently, in the \(U\)-stable case,
\[
L+\operatorname{col}(C)=L+\operatorname{col}(U^{-1}C)
\quad\Longleftrightarrow\quad
\bar U^{-1}S(C)=S(C).
\]
Without \(UL=L\), this simplification is invalid, although (1) remains exact.

**Explicit \(k=3\) example with unequal residue subgroups and isomorphic cokernels.** Take
\[
D=2I_3,\qquad
C=\begin{pmatrix}1&0&1\\0&1&1\\0&0&0\end{pmatrix},
\]
so \(L=2\mathbb Z^3\), \(G=(\mathbb Z/2)^3\). Let \(U\) swap coordinates \(1\) and \(3\). Then
\[
S(C)=\operatorname{span}_{\mathbb F_2}\{\bar e_1,\bar e_2\},\qquad
S(U^{-1}C)=\operatorname{span}_{\mathbb F_2}\{\bar e_3,\bar e_2\}.
\]
These planes are unequal: \(\bar e_1\in S(C)\setminus S(U^{-1}C)\), while \(\bar e_3\in S(U^{-1}C)\setminus S(C)\). Nevertheless both quotients are \(\mathbb Z/2\):
\[
G/S(C)\cong\mathbb Z/2,\qquad G/S(U^{-1}C)\cong\mathbb Z/2.
\]
Thus unequal generated residue subgroups can have isomorphic augmented cokernels. Conversely, the criterion (1), not merely equality of cokernel types, is required for equality of generated lattices.

### 2. When can the base SNF alone determine the augmented cokernel?

Let the available information constrain the appended subgroup to a class \(\mathcal H(G)\) of subgroups of \(G\). The base SNF alone determines the cokernel type exactly when
\[
G/H\cong G/H' \quad\text{for every }H,H'\in\mathcal H(G). \tag{2}
\]
This is the exact general condition; the following special cases separate the usual situations.

1. **Trivial appended subgroup.** If it is guaranteed that \(S(C)=0\), then \(G/S(C)\cong G\).  
2. **Full appended subgroup.** If it is guaranteed that \(S(C)=G\), then the augmented cokernel is zero.  
3. **Aut\((G)\)-invariance alone is not sufficient.** For
   \[
   G=\mathbb Z/4\oplus\mathbb Z/2,
   \]
   both \(2G=\langle 2e_1\rangle\) and the socle \(G[2]=\langle 2e_1,e_2\rangle\) are characteristic, hence Aut\((G)\)-invariant. But
   \[
   G/(2G)\cong (\mathbb Z/2)^2,\qquad
   G/G[2]\cong \mathbb Z/2.
   \]
   Thus knowing only that \(S(C)\) is characteristic does not determine the quotient. One must also know enough of its size/type, or verify (2) directly for the allowed characteristic subgroups.  
4. **Order data can still fail.** In \(G=(\mathbb Z/4)^2\), the two subgroups
   \[
   H_1=\langle e_1\rangle,\qquad H_2=\langle 2e_1,2e_2\rangle
   \]
   both have order \(4\), but
   \[
   G/H_1\cong \mathbb Z/4,\qquad G/H_2\cong(\mathbb Z/2)^2.
   \]
   Hence the order of the appended subgroup alone does not determine the quotient in a non-elementary finite abelian group. Position/residue data are needed.  
5. **Useful order-forced cases.** If \(G\) is finite cyclic, a subgroup is uniquely determined by its order, so \(|S(C)|\) determines \(G/S(C)\). If \(G\) is elementary abelian \(p\)-group, every subgroup of order \(p^s\) has quotient \((\mathbb Z/p)^{r-s}\). Also, whenever the resulting quotient order is squarefree, every abelian group of that order is cyclic, so the quotient type is forced. Trivial/full and prime quotient order are immediate subcases. These statements do not generally extend to groups with free summands or to non-elementary \(p\)-groups.  
6. **Free parts.** If \(G\cong\mathbb Z^r\oplus T\), finite torsion order data does not determine the rank of the image in the free quotient. Rank/image-intersection data, or actual residue classes, are additionally required.

### 3. Explicit four-row rank-deficient audit

Use the non-diagonal rank-three matrix
\[
D=\begin{pmatrix}
1&0&1&0\\
0&1&0&0\\
0&0&2&0\\
0&0&2&0
\end{pmatrix}.
\]
Its columns generate
\[
L_D=\langle e_1,e_2,2(e_3+e_4)\rangle,
\]
because the third column is \(e_1+2(e_3+e_4)\). Hence
\[
G_D=\mathbb Z^4/L_D\cong \mathbb Z\oplus\mathbb Z/2.
\]

Append cumulatively the five columns
\[
c_1=(0,0,2,0)^T,\quad
c_2=(0,0,1,1)^T,\quad
c_3=(0,0,2,2)^T,\quad
c_4=(0,0,4,0)^T,\quad
c_5=(0,0,1,0)^T.
\]
For a matrix \(A\), let \(\Delta_k(A)\) be the gcd of all \(k\times k\) minors, with \(\Delta_0=1\) and \(\Delta_k=0\) above its rank. The Smith diagonal entries satisfy \(s_k=\Delta_k/\Delta_{k-1}\). Exact results are:

| Matrix | Cumulative columns | Quotient \(G_D/S\) | SNF \((s_1,s_2,s_3,s_4)\) | \((\Delta_1,\Delta_2,\Delta_3,\Delta_4)\) | Free rank | Torsion |
|---|---|---|---|---|---|---|
| \(D\) | none | \(\mathbb Z\oplus\mathbb Z/2\) | \((1,1,2,0)\) | \((1,1,2,0)\) | 1 | \(\mathbb Z/2\) |
| \([D\mid c_1]\) | \(c_1\) | \((\mathbb Z/2)^2\) | \((1,1,2,2)\) | \((1,1,2,4)\) | 0 | \((\mathbb Z/2)^2\) |
| \([D\mid c_1,c_2]\) | \(c_1,c_2\) | \(\mathbb Z/2\) | \((1,1,1,2)\) | \((1,1,1,2)\) | 0 | \(\mathbb Z/2\) |
| \([D\mid c_1,c_2,c_3]\) | first three | \(\mathbb Z/2\) | \((1,1,1,2)\) | \((1,1,1,2)\) | 0 | \(\mathbb Z/2\) |
| \([D\mid c_1,\dots,c_4]\) | first four | \(\mathbb Z/2\) | \((1,1,1,2)\) | \((1,1,1,2)\) | 0 | \(\mathbb Z/2\) |
| \([D\mid c_1,\dots,c_5]\) | all five | \(0\) | \((1,1,1,1)\) | \((1,1,1,1)\) | 0 | trivial |

In the reduction to the \((e_3,e_4)\)-plane: \(c_1\) imposes \(2e_3\in L\), \(c_2\) imposes \(e_3+e_4\), \(c_3=2c_2\) in reduced coordinates, \(c_4=2c_1\)-multiple, and \(c_5\) supplies the odd free direction that kills the remaining \(\mathbb Z/2\).

Now compare a second five-column set
\[
g_j=(0,0,j,j)^T,\qquad j=1,\dots,5,
\]
on the **same** \(D\). Since \(g_1=(0,0,1,1)\) already enlarges \(2(e_3+e_4)\) to the primitive line \((e_3+e_4)\), the later multiples add nothing. Thus
\[
[D\mid g_1,\dots,g_5]:
\quad
\mathbb Z^4/L\cong\mathbb Z,\quad
\operatorname{SNF}=(1,1,1,0),\quad
(\Delta_1,\Delta_2,\Delta_3,\Delta_4)=(1,1,1,0),
\]
with free rank \(1\) and trivial torsion.

Finally take the base matrix
\[
D'=\begin{pmatrix}
1&0&0&0\\
0&1&0&0\\
0&0&2&0\\
0&0&0&0
\end{pmatrix},
\]
generating \(\langle e_1,e_2,2e_3\rangle\). Its SNF and determinant divisors agree with those of \(D\):
\[
\operatorname{SNF}(D')=(1,1,2,0),\qquad
(\Delta_1,\Delta_2,\Delta_3,\Delta_4)=(1,1,2,0),
\]
and also \(G_{D'}\cong\mathbb Z\oplus\mathbb Z/2\). Yet with the same appended set \(g_1,\dots,g_5\), the relations \(2e_3=0\) and \(e_3+e_4=0\) yield
\[
[D'\mid g_1,\dots,g_5]:
\quad G_{D'}/S\cong\mathbb Z/2,\quad
\operatorname{SNF}=(1,1,1,2),\quad
(\Delta_1,\Delta_2,\Delta_3,\Delta_4)=(1,1,1,2),
\]
with free rank \(0\) and torsion \(\mathbb Z/2\). Thus equal base SNF and the same appended columns can give different augmented quotients once the embedding of the base sublattice differs.

### 4. R1/R2 status

The general-\(k\) theorem (1) removes the prior restriction to cyclic/single-column residue criteria, while the subgroup quotient formulation \(S(C)\le G\) builds reusable structure. The examples certifying insufficiency of base SNF are truth/refutation checks. Such certification/refutation may trigger an obstruction report or a later construction, but by itself it is not yet an autonomous mathematical rule beyond R1/R2. No genuine isolated third progress rule was exhibited in this round; the round mixes R1, R2, and meta-level certification, so its classification is ambiguous. The status of protocol-level certification as a possible additional rule remains unresolved.

Nothing here introduces a metric, connection, physical gauge group, \(U(1)\), \(SU(2)\), or \(SU(3)\). Torsion factors such as \(\mathbb Z/2\) are finite algebraic invariant factors only. Historical \(c_1,\dots,c_8\) and the seven-break \(E\) remain untouched and unresolved.

```json
{
  "round": "RW-025",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "residue subgroup S(C)=<pi(c_j)> in G=Z^m/L",
    "GL_m lattice-membership witness equations",
    "Aut(G)-invariant appended subgroup",
    "base-SNF inference family criterion",
    "determinantal-divisor tuple (Delta_1,...,Delta_4)",
    "augmented-base SNF non-inference"
  ],
  "claims": [
    {
      "id": "RW25-C1",
      "status": "PROVED",
      "text": "For C in Mat_{m x k}(Z) and U in GL_m(Z), L+col(C)=L+col(U^-1 C) iff S(C)=S(U^-1 C) in G=Z^m/L, equivalently iff integer matrices X,Y,X',Y' satisfying U^-1 C=DX+CY and C=DX'+U^-1 C Y' exist."
    },
    {
      "id": "RW25-C2",
      "status": "PROVED",
      "text": "If UL=L, then U induces Ubar in Aut(G), S(U^-1 C)=Ubar^-1 S(C), and lattice equality holds iff S(C) is Ubar-invariant; without UL=L this simplification is not valid."
    },
    {
      "id": "RW25-C3",
      "status": "CHECKED",
      "text": "For D=2I_3, C=(e1,e2,e1+e2), and U swapping coordinates 1 and 3, S(C) and S(U^-1 C) are unequal planes in F_2^3 but both quotients are isomorphic to Z/2."
    },
    {
      "id": "RW25-C4",
      "status": "PROVED",
      "text": "Given base type G and allowed subgroup class H(G), the base SNF alone determines the augmented cokernel type iff G/H is isomorphic for all H in H(G)."
    },
    {
      "id": "RW25-C5",
      "status": "CHECKED",
      "text": "In G=Z/4+Z/2, the characteristic subgroups 2G and G[2] have quotients (Z/2)^2 and Z/2 respectively, so Aut(G)-invariance alone is insufficient."
    },
    {
      "id": "RW25-C6",
      "status": "CHECKED",
      "text": "In G=(Z/4)^2, subgroups <e1> and <2e1,2e2> both have order 4 but quotients Z/4 and (Z/2)^2, so subgroup order alone can be insufficient."
    },
    {
      "id": "RW25-C7",
      "status": "PROVED",
      "text": "Finite cyclic G (subgroup order determines subgroup), elementary abelian p-groups (subgroup order determines quotient type), and quotients of squarefree order (necessarily cyclic) are order-forced cases; free parts require rank/intersection data."
    },
    {
      "id": "RW25-C8",
      "status": "CHECKED",
      "text": "The non-diagonal rank-three D and five cumulative appended columns c1..c5 give exact Delta/SNF stages (1,1,2,0)->(1,1,2,4)->(1,1,1,2)->(1,1,1,2)->(1,1,1,2)->(1,1,1,1), with free rank and torsion as tabulated."
    },
    {
      "id": "RW25-C9",
      "status": "CHECKED",
      "text": "On the same D, appended set g_j=j(e3+e4) gives SNF (1,1,1,0) and quotient Z; on D' with equal base SNF (1,1,2,0), the same g_j give SNF (1,1,1,2) and quotient Z/2."
    },
    {
      "id": "RW25-C10",
      "status": "UNRESOLVED",
      "text": "No genuine autonomous third progress rule beyond R1/R2 was proved; certification/refutation remains operational meta-checking that may trigger R1 or R2, and whether it should count as a new rule is unresolved."
    },
    {
      "id": "RW25-C11",
      "status": "UNRESOLVED",
      "text": "Historical c1 through c8 and the seven-break E were not reconstructed or evaluated and remain UNRESOLVED; RW-021 S1/S2 remain conditional."
    }
  ],
  "countermodels": [
    "k=3 U-stable permutation example: unequal residue planes in (Z/2)^3 have isomorphic Z/2 cokernels, so cokernel isomorphism does not imply residue-subgroup equality.",
    "G=Z/4+Z/2: characteristic subgroups 2G and G[2] yield different quotient types, refuting invariance alone.",
    "G=(Z/4)^2: order-4 subgroups <e1> and <2e1,2e2> yield Z/4 and (Z/2)^2, refuting subgroup order alone.",
    "D and D' with equal SNF (1,1,2,0) and identical appended set g_1..g_5 yield quotients Z and Z/2, refuting inference from base SNF plus identical column count."
  ],
  "operads": [
    {
      "name": "AugmentedResidueSubgroupMembership",
      "scope": "Integer matrices D and C, quotient G=Z^m/col(D), and left GL_m matrices U; exact generated-lattice equality via subgroup equality in G and integer membership witnesses.",
      "evidence": "RW25-C1, RW25-C2, RW25-C3.",
      "open_obligations": "Characterize minimal witnesses for nonstable U; extend audits to arbitrary rank and arbitrary numbers of columns; nonabelian variants only if later composition is introduced."
    },
    {
      "name": "BaseSNFInferenceAudit",
      "scope": "Finite or finitely generated abelian base cokernels together with constraints on appended subgroup position, order, characteristicity, or triviality.",
      "evidence": "RW25-C4, RW25-C5, RW25-C6, RW25-C7, RW25-C9.",
      "open_obligations": "Classify Aut(G)-invariant subgroups with order/type data for general finite abelian groups; extend systematically to free parts; decide when order plus exponent data suffices."
    },
    {
      "name": "RankDeficientAugmentedSmithAudit",
      "scope": "Four-row rank-deficient integer bases with cumulative appended columns, tracking all determinantal divisors, SNF, free rank, and torsion.",
      "evidence": "RW25-C8, RW25-C9.",
      "open_obligations": "Generalize beyond diagonal-equivalent examples and the present five-column sequence; compare non-saturated bases with equal SNF and equal residue-side constraints."
    }
  ],
  "antibodies": [
    {
      "name": "Same-Cokernel-Type-Not-Same-ResidueSubgroup",
      "scope": "Augmented integer matrices where U^-1 acts on appended columns while the base lattice is held fixed.",
      "evidence": "The k=3 unequal-plane example in (Z/2)^3.",
      "open_obligations": "Determine when isomorphism type plus subgroup order forces subgroup equality; find sharp criteria beyond U-stability."
    },
    {
      "name": "Base-SNF-Alone-Not-Augmented-Cokernel",
      "scope": "Comparisons of same abstract base cokernel type with different sublattice embeddings or different appended residue positions.",
      "evidence": "D versus D' with g_1..g_5; Z/4^2 equal-order subgroups.",
      "open_obligations": "Characterize minimal additional residue data needed for every finite abelian base type and for bases with free summands."
    },
    {
      "name": "Characteristic-Alone-Not-Enough",
      "scope": "Finite abelian groups and appended subgroups guaranteed only to be Aut(G)-invariant.",
      "evidence": "Z/4+Z/2 with 2G and G[2].",
      "open_obligations": "Classify cases where size/type of a characteristic subgroup does force the quotient type."
    },
    {
      "name": "Subgroup-Order-Alone-Not-Enough",
      "scope": "Non-elementary finite abelian groups and noncyclic free parts.",
      "evidence": "Z/4^2 equal order-4 subgroups with different quotients.",
      "open_obligations": "Give exact order-plus-type criteria across all finite abelian p-groups."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The general-k membership theorem removes a prior structural limitation (R1) and constructs a reusable subgroup-quotient formulation (R2); the counterexamples and refuse/certify checks are meta-level certification outside a single genus. No isolated genuine third rule was established, but protocol-level certification remains a candidate for separate treatment.",
  "ledger_line": "RW-025 [ambiguous]: general-k lattice equality iff residue subgroups equal; k=3 unequal planes iso cokernel; Aut/order criteria; 4-row D five-stage Delta/SNF table; C'/D' compare; no new R1/R2 rule; c1..c8/E unresolved.",
  "open_obligations": [
    "Keep historical c1 through c8 and the seven-break E UNRESOLVED; invent no missing occurrence/sign tables.",
    "Keep the h=2 strict failure separate from the unresolved occurrence-parity condition.",
    "Keep RW-021 S1/S2 conditional and recover or invent no M.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Classify Aut(G)-invariant subgroups with order/type data for finite abelian groups, including same-order characteristic counterexamples if any.",
    "Extend base-SNF inference criteria systematically to groups with free summands and to rank/intersection data.",
    "Determine operationally whether certification/refutation is a genuine additional rule or only a meta-check triggering R1/R2."
  ],
  "next_prompt": "ROUND RW-026: CHARACTERISTIC SUBGROUPS WITH ORDER/TYPE DATA AND FREE-PART INFERENCE. Start from G=coker(D). (1) For finite abelian 2-groups of order at most 64 and 3-groups of order at most 81, enumerate symbolically all Aut(G)-invariant subgroups H; classify exactly when G together with |H|, exponent(H), or the abstract type of H determines the isomorphism type of G/H. Exhibit same-order characteristic subgroups with nonisomorphic quotients if they exist, or prove absence in this range. (2) For G=Z^r plus finite torsion T, derive exact conditions on rank and image-intersection data that determine G/H; distinguish finite order/torsion data from free-rank data and give finite examples. (3) Using one non-diagonal 4x4 rank-three D, compare two appended sets C and C' having equal column count and equal gcd of residue orders but different quotient type, or prove impossibility; tabulate all determinantal divisors and SNF stages. (4) Continue the R1/R2 test: decide whether certification/refutation is a third rule or a meta-check that only triggers R1/R2; if undecidable, record UNRESOLVED. Restrictions: keep RW-021 S1/S2 conditional; recover or invent no M; keep h=2 strict failure separate from occurrence parity; keep c1..c8 and seven-break E UNRESOLVED; invent no table; introduce no 3-cell absent witnessed H2/H1 fusion. End with the exact RECORD JSON."
}
```