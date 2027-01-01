# 1. Aut-invariant characteristic pairs for the 2-primary groups of order \(2^7\) and \(2^8\)

Write a finite abelian \(2\)-group as
\[
A(\lambda)=\bigoplus_{i=1}^{r}\mathbf Z/2^{\lambda_i}\mathbf Z,\qquad
\lambda=(\lambda_1\ge \lambda_2\ge\cdots\ge\lambda_r>0),
\]
and use the same partition notation for subgroup types.

Every subgroup \(p^iA[2^j]\) is characteristic. Sums of such subgroups are the **regular characteristic subgroups**. Direct checking against the elementary automorphisms that shear one cyclic summand by elements of no greater order shows that the only possible additional characteristic subgroups occur when
\[
\lambda_1>\lambda_2>\lambda_3\quad\text{(where }\lambda_3\text{ is omitted if }r=2)
\quad\text{and}\quad \lambda_1-\lambda_2\ge2.
\]
Put \(a=\lambda_1\), \(b=\lambda_2\). Then, for
\[
r=b,b+1,\ldots,a-2,
\]
there is an additional characteristic cyclic subgroup
\[
H_r=\bigl\langle 2^r e_1+2^{b-1}e_2\bigr\rangle,
\]
of type \((a-r)\). Thus the additional subgroup types are cyclic types
\[
(2),(3),\ldots,(a-b),
\]
one distinguished subgroup for each type. The lower summands do not change the criterion: the multiplier \(2^{b-1}\) kills every summand of order at most \(2^b\) modulo \(2\), and \(2^r\) with \(r\ge b\) kills all additions from lower summands. A higher summand is the obstruction to using an internal gap: the top gap must itself satisfy the condition.

The criterion can be phrased as: **the first two positions must be strict, their gap must be at least two, and the second value must occur exactly once**. This is stronger than merely asking for some unique part, and stronger than asking for a unique largest part with a repeated second entry.

The finite verification for all partitions of \(7\) and \(8\) is as follows. Here R means all characteristic subgroups are regular; E means regular subgroups together with the displayed additional cyclic types.

### Total degree \(7\)

| partition | status / extra types |
|---|---|
| \((7)\) | R |
| \((6,1)\) | E: \((2),(3),(4),(5)\) |
| \((5,2)\) | E: \((2),(3)\) |
| \((5,1,1)\) | R |
| \((4,3)\) | R |
| \((4,2,1)\) | E: \((2)\) |
| \((4,1,1,1)\) | R |
| \((3,3,1)\) | R |
| \((3,2,2)\) | R |
| \((3,2,1,1)\) | R |
| \((3,1,1,1,1)\) | R |
| \((2,2,2,1)\) | R |
| \((2,2,1,1,1)\) | R |
| \((2,1,1,1,1,1)\) | R |
| \((1^7)\) | R |

### Total degree \(8\)

| partition | status / extra types |
|---|---|
| \((8)\) | R |
| \((7,1)\) | E: \((2),(3),(4),(5),(6)\) |
| \((6,2)\) | E: \((2),(3),(4)\) |
| \((6,1,1)\) | R |
| \((5,3)\) | E: \((2),(3)\) |
| \((5,2,1)\) | E: \((2),(3)\) |
| \((5,1,1,1)\) | R |
| \((4,4)\) | R |
| \((4,3,1)\) | R |
| \((4,2,2)\) | R |
| \((4,2,1,1)\) | E: \((2)\) |
| \((4,1^4)\) | R |
| \((3,3,2)\) | R |
| \((3,3,1,1)\) | R |
| \((3,2,2,1)\) | R |
| \((3,2,1,1,1)\) | R |
| \((3,1^5)\) | R |
| \((2^4)\) | R |
| \((2,2,2,1,1)\) | R |
| \((2,2,1,1,1,1)\) | R |
| \((2,1^6)\) | R |
| \((1^8)\) | R |

In particular, the exceptions at degree \(7\) are
\[
(6,1),\ (5,2),\ (4,2,1),
\]
and at degree \(8\) are
\[
(7,1),\ (6,2),\ (5,3),\ (5,2,1),\ (4,2,1,1).
\]
The partition \((4,3,1)\) is not exceptional: although the internal pair \(3,1\) has gap \(2\), the adjacent higher summand \(4\) permits the shear
\[
e_{3}\longmapsto e_{3}+2e_{4}
\]
and sends \(\langle 2e_3+e_1\rangle\) to a distinct subgroup. This is an explicit counterexample to the broader “any unique part with a later gap at least \(2\)” formulation. Likewise \((5,1,1)\) fails because the two order-\(2\) summands can be mixed by \(\mathrm{Aut}(A)\). Thus the precise top-two formulation has no counterexample in degrees \(7\) and \(8\).

### Equal order, equal subgroup type, equal ambient type are distinct

These notions cannot be interchanged:

1. **Equal order, different subgroup type:** in \(A=(2,2)\), both \(\mathbf Z/4\) and \(\mathbf Z/2\oplus\mathbf Z/2\) have order \(4\).
2. **Equal subgroup type, different embedding:** in \(A=(3,1)\), both
   \[
   \langle 2e_1\rangle\quad\text{and}\quad\langle 2e_1+e_2\rangle
   \]
   are characteristic cyclic groups of type \((2)\), but their quotients are respectively \((1,1)\) and \((2)\). Here even the ambient type and subgroup type coincide.
3. **Equal ambient order, different ambient type:** \((3,1)\) and \((2,2)\) both have order \(16\), but are nonisomorphic.
4. **Equal ambient type and subgroup type, different quotient:** this is illustrated by the two characteristic \(\mathbf Z/4\)'s in \(A=(3,1)\) just displayed.

## 2. Exact rank-two, two-residue orbit tables

Let
\[
A=\mathbf Z/2^a\mathbf Z\oplus \mathbf Z/2^b\mathbf Z
\]
and let the two appended residues generate a subgroup \(B\le A\). Since \(B\) has rank at most two, two columns suffice. The orbit under
\(\operatorname{Aut}(A)\times\operatorname{Aut}(B)\) is the same as the orbit of the image subgroup \(B\) under \(\operatorname{Aut}(A)\). We record separately the subgroup type \(B\) and the Smith normal form \(Q\) of \([D\mid C]\), i.e. the presented quotient \(A/B\). Trivial type is denoted by \(\varnothing\).

### \(A\) of type \((3,1)=\mathbf Z/8\oplus\mathbf Z/2\)

Writing \(e_1\) of order \(8\), \(e_2\) of order \(2\):

| canonical \(B\) | type \(B\) | SNF \(A/B\) |
|---|---|---|
| \(0\) | \(\varnothing\) | \((3,1)\) |
| \(\langle4e_1\rangle\) | \((1)\) | \((2,1)\) |
| \(\langle e_2\rangle\) | \((1)\) | \((3)\) |
| \(\langle4e_1,e_2\rangle\) | \((1,1)\) | \((2)\) |
| \(\langle2e_1\rangle\) | \((2)\) | \((1,1)\) |
| \(\langle2e_1+e_2\rangle\) | \((2)\) | \((2)\) |
| \(\langle e_1\rangle\) | \((3)\) | \((1)\) |
| \(\langle2e_1,e_2\rangle\) | \((2,1)\) | \((1)\) |
| \(A\) | \((3,1)\) | \(\varnothing\) |

There are \(9\) orbits.

### \(A\) of type \((3,2)=\mathbf Z/8\oplus\mathbf Z/4\)

| canonical \(B\) | type \(B\) | SNF \(A/B\) |
|---|---|---|
| \(0\) | \(\varnothing\) | \((3,2)\) |
| \(\langle4e_1\rangle\) | \((1)\) | \((2,2)\) |
| \(\langle2e_2\rangle\) | \((1)\) | \((3,1)\) |
| \(\langle4e_1,2e_2\rangle\) | \((1,1)\) | \((2,1)\) |
| \(\langle2e_1\rangle\) | \((2)\) | \((2,1)\) |
| \(\langle e_2\rangle\) | \((2)\) | \((3)\) |
| \(\langle e_1\rangle\) | \((3)\) | \((2)\) |
| \(\langle2e_1,2e_2\rangle\) | \((2,1)\) | \((1,1)\) |
| \(\langle e_2,4e_1\rangle\) | \((2,1)\) | \((2)\) |
| \(\langle2e_1,e_2\rangle\) | \((2,2)\) | \((1)\) |
| \(\langle e_1,2e_2\rangle\) | \((3,1)\) | \((1)\) |
| \(A\) | \((3,2)\) | \(\varnothing\) |

There are \(12\) orbits.

### \(A\) of type \((2,2)=\mathbf Z/4\oplus\mathbf Z/4\)

| canonical \(B\) | type \(B\) | SNF \(A/B\) |
|---|---|---|
| \(0\) | \(\varnothing\) | \((2,2)\) |
| \(\langle2e_1\rangle\) | \((1)\) | \((2,1)\) |
| \(\langle2e_1,2e_2\rangle\) | \((1,1)\) | \((1,1)\) |
| \(\langle e_1\rangle\) | \((2)\) | \((2)\) |
| \(\ker(\epsilon_1+\epsilon_2\bmod2)\) | \((2,1)\) | \((1)\) |
| \(A\) | \((2,2)\) | \(\varnothing\) |

There are \(6\) orbits.

In these three tables the pair (type \(B\), SNF \(A/B\)) happens to separate the listed orbits. The SNF alone does **not**: for example, in type \((3,1)\) the value \(Q=(2)\) occurs both for \(B=(1,1)\) and for \(B=(2)\), while \(Q=(1)\) occurs for both \(B=(3)\) and \(B=(2,1)\). Thus Smith normal form of the presented quotient is not an Aut-orbit invariant warm enough to replace the embedding record.

## 3. Filtered-profile tests

For a \(p\)-primary ambient group \(A_p\) and subgroup \(L_p\), let the unindexed intersection profile be the sequence of isomorphism types
\[
\Phi_p(L_p)=\bigl(\operatorname{type}(L_p\cap p^kA_p)\bigr)_{k\ge0}.
\]
This records neither the index of the intersection inside \(L_p\), nor joint intersections when several residues are imposed, nor the free/lattice position in a rank-deficient presentation.

### 3.1 The requested \(D=\operatorname{diag}(4,2)\) two-residue test

Let \(A=\mathbf Z/4\oplus\mathbf Z/2\), generated by \(e_1,e_2\), and set
\[
a=2e_1,\qquad b=e_2,\qquad c=e_2+2e_1.
\]
Compare the two column pairs
\[
C_I=(b,b),\qquad C_{II}=(b,c).
\]
Individually, both \(b\) and \(c\) generate an order-\(2\) subgroup not contained in \(2A=\langle2e_1\rangle\). Hence their individual filtered profiles are identical:
\[
\Phi_2(\langle b\rangle)=\Phi_2(\langle c\rangle)
=\bigl(\operatorname{type}(1),0,0,\ldots\bigr).
\]
Jointly, however,
\[
\langle b,b\rangle=\langle b\rangle,\qquad
\langle b,c\rangle=\langle b,2e_1\rangle=A[2].
\]
Thus
\[
\langle b,b\rangle\cap 2A=0,
\qquad
\langle b,c\rangle\cap 2A=\langle2e_1\rangle\cong\mathbf Z/2.
\]
The quotients are also different:
\[
A/\langle b\rangle\cong\mathbf Z/4\cong\text{type }(2),
\qquad
A/A[2]\cong\mathbf Z/2\cong\text{type }(1).
\]
The SNFs of \([D\mid C_I]\) and \([D\mid C_{II}]\) are respectively \((1,4)\) and \((1,2)\). Therefore individual primewise profiles do not determine even the joint intersection profile.

### 3.2 Rank-deficient counterexample

Take
\[
D=\operatorname{diag}(4,0),\qquad A=\mathbf Z/4\oplus\mathbf Z.
\]
Let \(e\) generate the torsion summand and \(f\) the free summand, and compare
\[
L_0=\langle2f\rangle,\qquad L_e=\langle2f+e\rangle.
\]
Both have free rank \(1\) and trivial torsion intersection. For every prime \(p\) and every \(k\ge0\), the intersections \(L_0\cap p^kA\) and \(L_e\cap p^kA\) are abstractly infinite cyclic, hence their unindexed primewise intersection types agree at every level. Nevertheless
\[
A/L_0\cong \mathbf Z/4\oplus\mathbf Z/2,
\qquad
A/L_e\cong \mathbf Z/8,
\]
because in the second case \(e=-2f\) forces \(8f=0\). Also \(L_0\) and \(L_e\) are not in the same \(\operatorname{Aut}(A)\)-orbit: every automorphic image of \(2f\) has even torsion coordinate, while \(2f+e\) has odd torsion coordinate.

At \(p=2\), the missing datum is visible in the index
\[
[L_0:L_0\cap2A]=1,\qquad [L_e:L_e\cap2A]=2.
\]
Thus rank-deficient cases require at least free rank plus lattice saturation/index data; abstract intersection types alone fail even before mixed primes are considered.

### 3.3 Mixed-prime test

Take
\[
D=\operatorname{diag}(12,6),\qquad
A=\mathbf Z/12\oplus\mathbf Z/6\cong
(\mathbf Z/4\oplus\mathbf Z/2)\oplus(\mathbf Z/3\oplus\mathbf Z/3).
\]
Under CRT put
\[
b=(0,3),\qquad c=(6,3).
\]
Their \(2\)-primary components are respectively \((0,1)\) and \((2,1)\) in
\(\mathbf Z/4\oplus\mathbf Z/2\), while both have trivial \(3\)-primary component. Consider
\[
C_I=(b,b),\qquad C_{II}=(b,c).
\]
Every individual primewise profile agrees, but the joint \(2\)-primary intersections differ exactly as in §3.1. Exact Smith normal forms are
\[
\operatorname{SNF}[D\mid C_I]=(3,12),
\qquad
\operatorname{SNF}[D\mid C_{II}]=(3,6).
\]
In primary form the quotients have \(2\)-parts \(\mathbf Z/4\) and \(\mathbf Z/2\), with the same \(3\)-part \(\mathbf Z/3\oplus\mathbf Z/3\). This confirms that separate prime reports do not repair failure to form the joint subgroup before profiling.

## 4. Selected lift and its scope

The witnessed obstruction is that the unindexed, individual-residue, primewise intersection profile is insufficient in both finite two-residue and rank-deficient settings. Three candidate lifts arise:

1. Keep the individual primewise profile and forbid duplicate residues — rejected: duplicates are legitimate presentations, and the rank-deficient collision has no duplicates or finite torsion profile distinction.
2. Pass immediately to full Aut-orbit canonicalization of the subgroup lattice — sufficient in principle, but costly and unnecessary for the two observed defects.
3. Form the complete subgroup \(L=\operatorname{im}C\) first, report its prime-primary joints, and record both isomorphism type and index of every \(L_p\cap p^kA_p\), plus free rank and saturation data in the rank-deficient case. This is the **selected lift**, called `JointIndexedPrimeFilteredProfile`.

This lift distinguishes all counterexamples above. It is not claimed complete for arbitrary rank or arbitrary free rank; that remains a verification obligation. No geometric, physical, or three-cell structure is introduced.

## 5. R1/R2 certification

Two operations were tested explicitly:

- **Accepted construction:** the exact rank-two orbit tables and the indexed joint profile. The former builds new canonical structure and is primarily R2; it also removes a witnessed ambiguity, so the two descriptions overlap.
- **Failed candidate:** the individual unindexed primewise profile. Testing and rejecting it against \(D=\operatorname{diag}(4,2)\), \(\operatorname{diag}(4,0)\) and \(\operatorname{diag}(12,6)\) removes no obstruction by itself and constructs no valid replacement. It is a certification/refutation operation and is neither R1 nor R2.

The finite correction of the characteristic-pair criterion (especially exclusion of \((4,3,1)\)) is naturally R1-like, while the new orbit tables are R2-like. Since this round contains R1, R2, and a genuine neither operation, the overall class is ambiguous. The existence of the certification/refutation operation shows that not every legitimate record-producing operation is R1 or R2 under the present meanings; no universal third rule is declared from this finite evidence. R1 and R2 overlap in constructions that both remove an ambiguity and add structure, but they do not collapse because the failed-candidate audit is neither.

```json
{
  "round": "RW-029",
  "selected_lift": {
    "name": "JointIndexedPrimeFilteredProfile",
    "obstruction": "Unindexed individual residue primewise filtered profiles collide for D=diag(4,2) pairs (b,b) vs (b,c), for rank-deficient D=diag(4,0) with L0=<2f> vs Le=<2f+e>, and for mixed-prime D=diag(12,6).",
    "structure": "First generate the joint subgroup L, then record primewise intersections L_p intersect p^k A_p together with their isomorphism types and indices in L_p; in rank-deficient cases also record free rank, saturation rank, and p-adic saturation indices of the free projection.",
    "retained": "Joint versus individual residue intersections, finite-torsion/free placement, mixed-prime decomposition, and the distinction between equal order, equal subgroup type, and equal ambient type.",
    "obligation": "Prove or refute completeness beyond the tested rank<=2 finite diagonal cases and the displayed rank-deficient family; check rank 3 and multiple free summands; compare with full Aut(A)-orbit classification.",
    "cost": "Finite Smith normal form, elementary divisor extraction, and subgroup-index computations; moderate.",
    "assumptions": [
      "Presentations are finitely generated abelian groups from diagonal D with columns C.",
      "The image subgroup L is formed before taking intersection profiles.",
      "Prime-primary decomposition is used only as an algebraic invariant, not as a physical decomposition."
    ]
  },
  "alternative_lifts": [
    {
      "name": "IndividualPrimewiseFilteredProfile",
      "why_not_selected": "Refuted by D=diag(4,2) duplicate-versus-joint pair, by D=diag(4,0), and by the mixed-prime CRT example."
    },
    {
      "name": "FullAutOrbitCanonicalization",
      "why_not_selected": "Sufficient but unnecessarily costly for the witnessed defects and not yet implemented uniformly for rank-deficient lattices."
    },
    {
      "name": "RawColumnPresentationCanonicalForm",
      "why_not_selected": "Retains presentation artifacts and still needs Aut(B) reduction; does not by itself track free saturation or joint filtered intersections."
    }
  ],
  "new_terms": [
    "Aut-invariant regular characteristic subgroup",
    "second-level multiplicity",
    "top-two characteristic obstruction",
    "joint indexed primewise filtered profile",
    "free saturation index"
  ],
  "claims": [
    {
      "id": "C1",
      "status": "CHECKED",
      "text": "For all 15 partitions of degree 7, the exceptional 2-primary types are (6,1),(5,2),(4,2,1); all others have only regular characteristic subgroups."
    },
    {
      "id": "C2",
      "status": "CHECKED",
      "text": "For all 22 partitions of degree 8, the exceptional 2-primary types are (7,1),(6,2),(5,3),(5,2,1),(4,2,1,1); (4,3,1) is not exceptional."
    },
    {
      "id": "C3",
      "status": "PROVED",
      "text": "Nonregular characteristic 2-primary pairs require strict first two parts a>b with a-b>=2 and b occurring once; then the extra subgroups are <2^r e1+2^(b-1)e2>, r=b,...,a-2, of cyclic types (2),...,(a-b)."
    },
    {
      "id": "C4",
      "status": "PROVED",
      "text": "In type (4,3,1), the shear e2 -> e2+2e3 moves <2e2+e3> to a different subgroup, so an internal gap below an adjacent top part does not create a characteristic subgroup."
    },
    {
      "id": "C5",
      "status": "CHECKED",
      "text": "There are respectively 9, 12, and 6 Aut(A)xAut(B) orbit types for rank two with m=2 in ambient types (3,1),(3,2),(2,2), with the displayed subgroup and quotient types."
    },
    {
      "id": "C6",
      "status": "PROVED",
      "text": "SNF of the presented quotient alone does not separate all orbit types; in ambient (3,1), quotient SNF (2) occurs for subgroup types (1,1) and (2)."
    },
    {
      "id": "C7",
      "status": "PROVED",
      "text": "In D=diag(4,2), residues b=e2 and c=e2+2e1 have identical individual profiles, while pairs (b,b) and (b,c) have different joint intersections with 2A and quotient types (2) versus (1)."
    },
    {
      "id": "C8",
      "status": "PROVED",
      "text": "In D=diag(4,0), L0=<2f> and Le=<2f+e> have identical abstract primewise intersection types at every level but quotients Z4+Z2 and Z8 and different saturation indices."
    },
    {
      "id": "C9",
      "status": "CHECKED",
      "text": "The mixed-prime CRT example with D=diag(12,6) has identical individual prime profiles but yields SNF (3,12) versus (3,6)."
    },
    {
      "id": "C10",
      "status": "UNRESOLVED",
      "text": "Universal completeness of JointIndexedPrimeFilteredProfile outside the tested rank<=2, small mixed-prime, and one-free-summand families is not established."
    },
    {
      "id": "C11",
      "status": "CHECKED",
      "text": "Rejecting the failed individual-profile candidate is neither R1 nor R2, while the accepted indexed joint construction is R2 with an R1 effect; the round is therefore ambiguous overall."
    }
  ],
  "countermodels": [
    "D=diag(4,2): C_I=(b,b) versus C_II=(b,c), b=e2, c=e2+2e1; individual profiles agree, joint intersections and quotients differ.",
    "D=diag(4,0): L0=<2f> versus Le=<2f+e>; all abstract primewise intersection types agree, quotients are (2,1)-finite versus (3), and Aut orbits differ.",
    "D=diag(12,6): CRT residues b=(0,3), c=(6,3); individual prime profiles agree while SNFs are (3,12) and (3,6).",
    "Characteristic-type countermodel: in A=(3,1), <2e1> and <2e1+e2> are both characteristic C4 subgroups but have quotients C2^2 and C4.",
    "Internal-gap countermodel: (4,3,1) has top gap 1 and an internal gap 2, but the top shear destroys invariance of the candidate subgroup."
  ],
  "operads": [
    {
      "name": "JointSubgroupOrbitRecord",
      "scope": "Finite presentable abelian groups with diagonal relations, subgroup generated by columns, and tested rank<=2 plus one-free-summand examples.",
      "evidence": "9/12/6 orbit tables and the D=diag(4,2), diag(4,0), diag(12,6) countermodels.",
      "open_obligations": "General rank, multiple free summands, arbitrary prime powers, and comparison with full Aut-orbit canonicalization."
    }
  ],
  "antibodies": [
    {
      "name": "Individual-Profile-Addition-Is-Not-Joint",
      "scope": "Residue-generated subgroups when more than one residue is present.",
      "evidence": "D=diag(4,2) and D=diag(12,6) pairs with identical individual profiles but different generated subgroup intersections.",
      "open_obligations": "Determine the minimal joint data needed when residue multiplicity varies."
    },
    {
      "name": "Abstract-Intersection-Type-Is-Not-RankDef-Embedding",
      "scope": "Rank-deficient diagonal presentations with a free part.",
      "evidence": "D=diag(4,0), L0=<2f> versus Le=<2f+e>.",
      "open_obligations": "Classify all free-saturation invariants needed for arbitrary free rank."
    },
    {
      "name": "Characteristic-Subgroup-Type-Does-Not-Fix-Embedding",
      "scope": "Finite 2-primary abelian groups with nonregular characteristic subgroups.",
      "evidence": "Two distinct characteristic C4 subgroups in type (3,1) with different quotients.",
      "open_obligations": "Record embedded characteristic pairs rather than subgroup types alone."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The correction of the characteristic criterion is R1-like, the orbit tables and indexed joint profile construct structure (R2), and rejection of the failed individual-profile candidate is a certification/refutation operation that is neither. R1 and R2 overlap in accepted constructions but do not collapse because the failed-candidate audit remains outside both.",
  "ledger_line": "RW-029 [ambiguous]: p2 exceptions n7=3,n8=5; (4,3,1) rejected; orbit tables 9/12/6; D4,2,D4,0,D12,6 profile collisions; selected JointIndexedProfile; failed candidate neither.",
  "open_obligations": [
    "Test completeness of JointIndexedPrimeFilteredProfile for rank 3 and for multiple free summands.",
    "Compare the indexed joint profile against full Aut(A)-orbit canonicalization on all small 2-primary groups.",
    "Extend the rank-two orbit table to odd primes and to m>2 columns where duplicate generators may alter presentation but not image.",
    "Keep c1 through c8 and the seven-break E UNRESOLVED; invent no occurrence or sign table.",
    "Keep h=2 separate from unresolved occurrence parity.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Keep RW-021 S1/S2 conditional and invent no missing M.",
    "Continue distinguishing pure certification moves from R1 and R2 rather than declaring a universal third rule."
  ],
  "next_prompt": "RW-030: Stress-test JointIndexedPrimeFilteredProfile. Enumerate 2-primary rank-3 diagonal types of total degree 4 and 5 with m<=3 columns, classify Aut(A)-orbits versus joint indexed profiles, and search specifically for two subgroups with equal joint filtered intersection types and indices but different Aut orbits or quotients. Include one rank-deficient case with two free summands and one mixed-prime CRT case. Independently verify that the sums and intersections of the extra characteristic subgroups in exceptional types (7,1),(5,3),(4,2,1,1) introduce no additional nonregular characteristic subgroup beyond the displayed cyclic H_r and regular subgroups. Keep c1..c8 and seven-break E unresolved, keep h=2 separate from parity, add no 3-cell absent witnessed H2/H1 fusion, and retain RW-021 S1/S2 as conditional. Apply the R1/R2 certification trigger to one accepted and one rejected operation and state explicitly whether a new neither-class move appears. End with the exact RECORD JSON."
}
```