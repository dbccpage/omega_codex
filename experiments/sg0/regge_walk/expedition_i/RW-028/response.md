# RW-028 — filtered residue data, small-rank extension orbits, and characteristic pairs

Work only with finitely generated abelian presentations. Let
\[
A=\bigoplus_{i=1}^s \mathbf Z/p^{\lambda_i},\qquad
\lambda_1\ge\cdots\ge\lambda_s,\quad s\le 3,
\]
and
\[
B=\bigoplus_{j=1}^m \mathbf Z/p^{a_j},\qquad m\le 3.
\]
For an extension class use
\[
\operatorname{Ext}^1(B,A)\cong\bigoplus_{j=1}^m A/p^{a_j}A,
\qquad (t_1,\ldots,t_m).
\]
This is a presentation of records, not a claim about any physical container.

## 1. Small-rank extension-tuple orbits

Represent \(t_j\) by coefficients \(x_{ij}\) modulo \(p^{\min(\lambda_i,a_j)}\). Arrange them in an \(s\times m\) matrix \(X\).

Filtered automorphisms of \(A\) are matrices \(U=(u_{ik})\) such that
\[
u_{ik}\equiv0\pmod{p^{\max(0,\lambda_i-\lambda_k)}}
\]
and the diagonal blocks of equal exponents are invertible. The analogous condition, with the \(a_j\), describes \(\operatorname{Aut}(B)\). The orbit problem is finite because every entry of \(X\) lies in a finite quotient of a cyclic \(p\)-group and the filtered automorphism groups are finite.

A finite canonical reduction is obtained by:

1. selecting a nonzero entry of maximal order-admissible height among the highest active filtered row/column blocks;
2. using a unit pivot to clear admissible entries in its row and column;
3. splitting off equal-exponent blocks only when both filtered row and column operations permit;
4. retaining the finitely many residual entries modulo the remaining \(p\)-powers.

This gives a finite list of filtered staircase matrices plus finite residual coefficients. For \(p=2\), every residue unit modulo \(2\) is \(1\); for \(p=3\), the two units \(\{\pm1\}\) must be retained until an admissible column/row normalization removes them. Reducing merely to entry valuations is therefore not generally valid; cancellations at the same height must be kept. The ranks \(s,m\le3\) ensure no additional structure beyond this filtered row-column reduction is needed. This is an explicit finite enumeration procedure for any specified exponent lists \((\lambda_i)\) and \((a_j)\), rather than a single table independent of the exponents.

The middle group \(E\) of the extension is the cokernel of
\[
M(X)=
\begin{pmatrix}
D_A & -X\\
0 & D_B
\end{pmatrix},
\qquad
D_A=\operatorname{diag}(p^{\lambda_1},\ldots,p^{\lambda_s}),\quad
D_B=\operatorname{diag}(p^{a_1},\ldots,p^{a_m}).
\]
Thus the Smith normal form determines the abstract middle-group type, while the filtered orbit of \(X\) determines extension equivalence. They need not coincide.

**Coincidence example.** Let \(p=2\), \(A=\mathbf Z/2\), \(B=\mathbf Z/2\oplus\mathbf Z/4\). The tuples
\[
(t_1,t_2)=(0,1),\qquad (1,1)
\]
are inequivalent under \(\operatorname{Aut}(A)\times\operatorname{Aut}(B)\). Indeed, an automorphism of \(B\) has the form \(b_1\mapsto b_1+\varepsilon\,2b_2\), and this cannot change the first coordinate in \(A=\mathbf Z/2\). Both extensions, however, have middle group
\[
\mathbf Z/2\oplus\mathbf Z/8.
\]
For \((0,1)\) this is immediate from \(2z_1=0,\ 4z_2=e\). For \((1,1)\), eliminating \(e\) gives relations \(2z_1=4z_2\), \(4z_1=0\), whose relation matrix has Smith invariants \((2,8)\).

**Separation example.** Let \(p=2\), \(A=\mathbf Z/4\oplus\mathbf Z/2\), \(B=\mathbf Z/2\). The two non-equivalent classes represented by the first and second coordinate vectors give middle groups respectively
\[
\mathbf Z/8\oplus\mathbf Z/2
\quad\text{and}\quad
\mathbf Z/4\oplus\mathbf Z/4.
\]
Hence equal small-rank orbit data cannot be inferred from middle-group type alone, nor conversely in general.

### 2. Characteristic subgroups in the 2-primary types of orders \(2^7\) and \(2^8\)

For a 2-group of type \(\lambda\), the relevant irregular construction is
\[
H=2A=\langle 2e_1,\ldots,2e_s\rangle ,
\]
and, when a part \(\lambda_i\) is unique and the smallest part \(\mu=\lambda_s\) is unique with \(\lambda_i-\mu\ge2\),
\[
H'=\bigl\langle 2e_i+e_s\bigr\rangle+
\bigl\langle 2e_j:j\ne i\bigr\rangle .
\]
Then \(H'\ne H\), both are invariant under every automorphism, and both have the same abstract type as \(2A\). The gap condition is necessary: it permits the shear of \(e_s\) by a socle element of order \(2^\mu\) to be absorbed by an even multiple of \(2e_i+e_s\). A unique smallest part prevents the socle-vector line from being mixed by \(\operatorname{GL}_r(2)\); a unique chosen part prevents an equal-exponent block from mixing a retained generator with the twisted one. The same construction can be repeated for every eligible unique part.

For the partitions of \(7\), the types admitting such distinct characteristic subgroups are
\[
(6,1),\quad (5,2),\quad (4,2,1).
\]
Types such as \((4,3)\) fail the gap condition, and \((5,1,1)\) fails uniqueness of the smallest part; \((6,1)\) is cyclic-pair type, while \((5,2)\) and \((4,2,1)\) are noncyclic pairs.

For the partitions of \(8\), the admitting types are
\[
(7,1),\quad (6,2),\quad (5,3),\quad (5,2,1),\quad
(4,3,1),\quad (3,2,2,1).
\]
Here \((7,1)\) gives a cyclic pair. All the others contain a noncyclic pair; in \((4,3,1)\) there are two eligible twists (using the unique parts \(4\) and \(3\) against the unique smallest part \(1\)). The remaining partitions of \(8\), including \((6,1,1)\), \((4,2,2)\), \((4,2,1,1)\), and \((3,3,2)\), admit none by the unique-part/gap criterion.

Terminology must be kept precise: “equal order” does not imply “isomorphic type.” In the construction above both equalities do hold, whereas in the elementary comparison \(\mathbf Z/4\oplus\mathbf Z/2\) the characteristic subgroups \(\langle2e_1\rangle\cong\mathbf Z/4\) and \(A[2]\cong\mathbf Z/2^2\) have equal order but different type.

### 3. Selected residue-data lift for quotients by generated residues

**SELECTED-LIFT: PrimewiseFilteredIntersectionProfile.**

*Obstruction:* scalar residue order and gcd do not decide the quotient type.
*Additional structure:* regard the residue generators as a subgroup \(H\le A\), split \(A\) into its \(p\)-primary parts \(A_{(p)}\), and record the sequence
\[
\kappa_p(H)=\bigl(\log_p|A_{(p)}|,\ \{\log_p|p^rA_{(p)}\cap H_{(p)}|\}_{r\ge1}\bigr).
\]
For rank-deficient presentations also record the rational rank of the saturated lattice generated by the presentation matrix and the residues, and retain the torsion filtration after saturation.
*Retained distinctions:* all intersections of the generated residue subgroup with the characteristic \(p\)-filtration, not merely its cardinality.
*Verification obligation:* prove that this profile determines the quotient type, and check it on the stated rank-deficient and mixed-prime examples.
*Mathematical cost:* finitely many integer invariants bounded by the exponent list; no new geometry or topology.
*External assumptions introduced:* finite generation, prime-primary decomposition, and interpretation of \(D,C\) as an integer presentation of an abelian quotient.

The verification follows from
\[
p^r(A_{(p)}/H_{(p)})\cong p^rA_{(p)}\big/\bigl(p^rA_{(p)}\cap H_{(p)}\bigr),
\]
so
\[
\log_p|p^r(A_{(p)}/H_{(p)})|
=\log_p|p^rA_{(p)}|-\log_p|p^rA_{(p)}\cap H_{(p)}|.
\]
These values determine all \(p^r\)-quotient layer dimensions, hence the entire quotient partition. Full \(\operatorname{Aut}(A)\)-orbit data is sufficient but stronger than required for quotient type alone.

For \(D=\operatorname{diag}(4,2)\) and a single residue of order \(2\):

- \(c=(2,0)^T\), with \(H\subseteq pA\), gives \(A/H\cong\mathbf Z/2\oplus\mathbf Z/2\);
- \(c=(0,1)^T\), with \(H\not\subseteq pA\), gives \(A/H\cong\mathbf Z/4\).

They have the same residue order and the same scalar gcd data, but different intersection profiles at \(r=1\).

A rank-deficient check is \(D=\operatorname{diag}(4,0)\): residues \(c_1=(2,0)^T\) and \(c_2=(0,1)^T\) give respectively
\[
\mathbf Z/2\oplus\mathbf Z
\quad\text{and}\quad
\mathbf Z/4,
\]
so rational saturation/free rank must be recorded alongside the torsion profile.

A mixed-prime check is \(D=\operatorname{diag}(12,6)\). Residues
\[
c_1=(2,0)^T,\qquad c_2=(0,1)^T
\]
both have order \(6\), but the quotients are respectively
\[
\mathbf Z/2\oplus\mathbf Z/6,\qquad \mathbf Z/12.
\]
The prime-primary profiles at \(2\) and \(3\) separate them; no cross-prime scalar invariant is needed beyond applying the same profile prime by prime.

### 4. R1/R2 certification audit

- **Positive certification:** the intersection-profile formula certifies the quotient invariant and distinguishes the two \(D=\operatorname{diag}(4,2)\) residues. This is an obstruction removal: it eliminates the observed inability of gcd/order data to decide the quotient.
- **Repairable refutation:** the naive rule “unique smallest part plus a unique higher part is sufficient” is refuted by \((4,3)\) (gap \(1\)). Repair adds the gap condition \(\lambda_i-\mu\ge2\). This is structure construction plus obstruction removal, not a new primitive rule.
- **Vocabulary failure:** “same-type characteristic subgroup” was ambiguous between equal order, equal abstract type, and equal ambient type. Splitting those predicates is pure audit and is not itself a third progress rule.

Thus the three trigger tests produce R1, R2/R1, and pure audit respectively. No operational case was found that is neither R1 nor R2 beyond vocabulary/audit correction.

```json
{
  "round": "RW-028",
  "selected_lift": {
    "name": "PrimewiseFilteredIntersectionProfile",
    "obstruction": "Scalar residue order and gcd do not determine the quotient type; equal values occur for Z2^2 versus Z4 when D=diag(4,2).",
    "structure": "For each prime, record |A_(p)|, all |p^r A_(p) cap H_(p)| for the residue-generated subgroup H, and, for rank-deficient presentations, the saturation/free rank and post-saturation torsion filtration.",
    "retained": "All characteristic p-filtration intersections of the generated residue subgroup, together with free-rank saturation data.",
    "obligation": "Prove and verify that the profile determines p-primary quotient layer orders, then check the D=diag(4,2), D=diag(4,0), and D=diag(12,6) examples.",
    "cost": "Finitely many integers bounded by the exponent list; no metric, topology, or geometric structure.",
    "assumptions": [
      "D and the residue columns define a finitely generated abelian presentation.",
      "Prime-primary decomposition applies to the resulting finite/free abelian group.",
      "Residue columns generate a subgroup H whose intersections with p^r A can be recorded."
    ]
  },
  "alternative_lifts": [
    {
      "name": "ScalarResidueOrderGcd",
      "why_not_selected": "Insufficient: c=(2,0) and c=(0,1) for D=diag(4,2) both give a residue of order 2 but yield Z2^2 and Z4."
    },
    {
      "name": "FullAutAOrbitOfResidueSubgroup",
      "why_not_selected": "Sufficient but stronger than necessary for quotient type; costs classification of filtered subgroup orbits rather than the required intersection profile."
    },
    {
      "name": "RawColumnMatrixPresentation",
      "why_not_selected": "Coordinate dependent and not invariant under filtered basis changes; raw residues are not canonical data."
    },
    {
      "name": "AppendedMatrixSmithNormalForm",
      "why_not_selected": "Correctly gives the quotient type as an output, but it is not the requested intrinsic residue-subgroup data and does not isolate which filtration intersections decide the type."
    }
  ],
  "new_terms": [
    "filtered extension-tuple orbit",
    "compatible Aut(B) mixing",
    "primewise filtered intersection profile",
    "irregular characteristic pair",
    "unique-part gap criterion",
    "midpoint coincidence versus separation"
  ],
  "claims": [
    {
      "id": "RW028-C1",
      "status": "PROVED",
      "text": "For fixed exponent lists and s,m<=3, filtered row-column reduction gives a finite enumeration of Aut(A)xAut(B) orbits of tuples in direct sum A/p^{a_j}A."
    },
    {
      "id": "RW028-C2",
      "status": "CHECKED",
      "text": "Extension-orbit coincidence and separation occur already for rank-one A: tuples (0,1) and (1,1) with A=Z/2 and B=Z/2+Z/4 have distinct orbits but isomorphic middle group Z/2+Z/8; A=Z/4+Z/2 with B=Z/2 separates Z/8+Z/2 from Z/4+Z/4."
    },
    {
      "id": "RW028-C3",
      "status": "CHECKED",
      "text": "Among partitions of 7, distinct characteristic subgroups of equal order and isomorphic type occur for (6,1), (5,2), and (4,2,1)."
    },
    {
      "id": "RW028-C4",
      "status": "CHECKED",
      "text": "Among partitions of 8, they occur for (7,1), (6,2), (5,3), (5,2,1), (4,3,1), and (3,2,2,1); noncyclic pairs occur in all listed except (7,1)."
    },
    {
      "id": "RW028-C5",
      "status": "PROVED",
      "text": "The primewise intersection profile determines the quotient p-primary type because |p^r(A_p/H_p)|=|p^r A_p|/|p^r A_p cap H_p|."
    },
    {
      "id": "RW028-C6",
      "status": "CHECKED",
      "text": "For D=diag(4,2), residues (2,0) and (0,1) have equal order but quotients Z2^2 and Z4; primewise profiles separate them."
    },
    {
      "id": "RW028-C7",
      "status": "CHECKED",
      "text": "For D=diag(12,6), residues (2,0) and (0,1) both of order 6 yield Z2+Z6 and Z12 respectively, so mixed-prime data must be retained primewise."
    },
    {
      "id": "RW028-C8",
      "status": "ASSUMED",
      "text": "No third operational progress rule is introduced; R1/R2 classification is retained, with vocabulary split treated only as audit."
    }
  ],
  "countermodels": [
    "D=diag(4,2): c=(2,0) gives Z2^2 while c=(0,1) gives Z4 despite equal residue order and scalar gcd data.",
    "Partition (4,3): unique smallest part 3 and unique larger part 4 do not create a characteristic twist pair because the gap is only 1.",
    "A=Z/2, B=Z/2+Z/4: tuples (0,1) and (1,1) are inequivalent extension orbits yet both give middle group Z/2+Z/8.",
    "D=diag(4,0): rank-deficient D shows that torsion intersection data alone cannot replace saturation/free-rank information."
  ],
  "operads": [
    {
      "name": "FilteredResidueQuotientProfile",
      "scope": "Finitely generated abelian presentations with residue-generated subgroup H and quotient by H, including finite and free parts.",
      "evidence": "Proved by characterisation of p^r(A/H) and checked on D=diag(4,2), D=diag(4,0), and D=diag(12,6).",
      "open_obligations": "Extend scope only if nonabelian composition or non-finitely generated records are explicitly introduced; keep Aut orbit classification separate from quotient-type classification."
    }
  ],
  "antibodies": [
    {
      "name": "ScalarOrderGcdNotEnoughForResidueEmbedding",
      "scope": "Abelian quotients by generated residue subgroups in groups with nontrivial p-filtration.",
      "evidence": "Z4+Z2 quotients Z2^2 and Z4 share residue order 2.",
      "open_obligations": "Test higher-rank multi-generator residues where individual profiles may need simultaneous intersection data."
    },
    {
      "name": "UniquePartNeedsGapForTwist",
      "scope": "2-primary characteristic-subgroup comparisons using the socle-twist construction.",
      "evidence": "Partition (4,3) fails; (4,2) and (5,3) succeed at gap >=2.",
      "open_obligations": "Verify scope beyond total exponent 8 before claiming a universal characteristic-subgroup theorem."
    },
    {
      "name": "ExtensionOrbitNotMiddleGroupType",
      "scope": "Abelian extension records with fixed A and B and filtered Aut equivalence.",
      "evidence": "Distinct tuples (0,1) and (1,1) for A=Z/2, B=Z/2+Z/4 both have middle group Z/2+Z/8.",
      "open_obligations": "Classify all rank-one A coincidence cases and determine whether rank>=2 adds new coincidences."
    },
    {
      "name": "SameTypeVocabularyAmbiguity",
      "scope": "Discussions comparing characteristic subgroups or quotient types.",
      "evidence": "Equal order is distinct from equal abstract isomorphism type and from equal ambient partition type.",
      "open_obligations": "Always state which of the three equalities is intended."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The round mixes R1 elimination of insufficient scalar residue data, R2 construction of the primewise filtered profile, and a pure vocabulary audit; no non-R1/R2 operational rule was found.",
  "ledger_line": "RW-028 [ambiguous] lift=PrimewiseFilteredIntersectionProfile: finite filtered orbit reduction; extension/middle-group coincidence and separation; 2-group pairs sum7/8; genuine gap>=2; counterexamples rank-def/mixed-prime; audit only extra.",
  "open_obligations": [
    "Independently re-enumerate the characteristic pairs for all partitions of 7 and 8 and test whether the unique-part/gap criterion needs qualification beyond total exponent 8.",
    "Complete rank-two and rank-three filtered orbit tables when equal exponents and nonzero residual units are present.",
    "Determine all coincidence cases between extension orbits and middle-group isomorphism beyond the exhibited rank-one A example.",
    "Keep RW-021 S1/S2 conditional and invent no missing M.",
    "Keep c1 through c8 and the seven-break E UNRESOLVED; invent no occurrence or sign table.",
    "Keep h=2 separate from unresolved occurrence parity.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Continue testing whether any operational move is neither R1 nor R2 rather than pure audit."
  ],
  "next_prompt": "RW-029: Independently verify the RW-028 characteristic-pair lists for all partitions of 7 and 8 using the Aut-invariant subgroup criterion, and determine whether the unique-part/gap>=2 rule has any exception; distinguish equal order, equal subgroup type, and equal ambient type explicitly. Extend the small-rank filtered extension-tuple classification by writing exact finite canonical forms for rank s=2 with exponent lists (3,1),(3,2),(2,2) and m=2, separating Aut(A)xAut(B) extension orbits from SNF of the middle group. Complete the rank-deficient and mixed-prime filtered-profile tests, including a two-residue D=diag(4,2) case where individual profiles agree but joint intersections differ. Apply the R1/R2 certification trigger to one accepted construction and one failed candidate, and report whether any operational move is neither R1 nor R2. Keep RW-021 S1/S2 conditional; keep c1..c8 and seven-break E unresolved; keep h=2 separate from parity; do not add a 3-cell without witnessed H2/H1 fusion. End with exact RECORD JSON."
}
```