# F/U — bidirectional construction contract

AuthorityEffect: None. U is upward lift (L in the original paper).
For each declared edge F : B → A, U : A → B, distinguish the two laws:
FU = id_A (coverage); UF = id_B (reconstruction). The latter must hold
for every upper presentation, not just the favourite one. If no total
lift is justified, use local HasLift/UniqueLift instead. Equality up to
isomorphism requires a declared equivalence, not mere record equality.

Given FU, UF iff F injective. For demand D : B → Q, a decoder exists
iff D is constant on fibres, given FU; decoder = D ∘ U. Equal F
reports and unequal D witnesses block every decoder.
Owner cross-reference: this is the section-hypothesis form of
`Aleph.Discovery.FiberDescent.factors_iff_fiberConstant` (merged
estate, PR #1274), which needs only a nonempty demand carrier
(`Nonempty Q`) and has an empty-demand counterexample; here FU
makes F surjective, so no `Nonempty Q` hypothesis is needed and
that counterexample does not apply. Same law, stronger hypothesis,
explicit decoder — not a new owner.
For adjacent edges A ↔ B ↔ C, F_total = F_AB ∘ F_BC,
U_total = U_BC ∘ U_AB. FU and UF compose; given FU on the upper
edge only (FU on the lower edge is not needed for the iff),
composite UF iff each UF holds. By induction this applies to
every finite chain of sections: N=0 is the identity edge (both
laws hold trivially), N=1 is the single edge, and the step peels
one upper edge at a time, using FU on that edge. One lost
distinction cannot be hidden by a later section. A conservative
exact repair is to keep the complete fibre witness
B ≃ Σ a : A, {b : B // F b = a}.
This is NOT compression. The smallest sufficient residual is not
open in the finite case: `Aleph.Discovery.FiberWidth.exists_side_fin_recoverable_iff`
(merged estate) gives the exact answer — a side record into
`Fin k` making demand q recoverable from report p exists iff
`sideWidth p q l ≤ k` on a listed carrier (full reconstruction is
the q = id case, max fibre cardinality). Cite that owner rather
than re-proving minimality here.
RoundTrip.lean contains the Lean proofs: kernel-checked under
Lean 4.35.0 and 4.33.0, all 12 theorems axiom-free (see
AlephMonster/BUILD_RECEIPT.txt).

## Upward: audit every step

For history records, F can erase the last commitment. For actual
mathematical objects, F must be defined on the stated category.
These are different maps. No total semantic U is certified for all
17 steps; the following is the edge-specific closure obligation.

| Step | Lower report / proposed upper lift | F and boundary of U |
|---|---|---|
| 1 | Admission state → admitted/refused outcome | Erase outcome; not-asked and refusal collide. No map from literal nothing. |
| 2 | Reports → comparison | Erase C; retain its rule and input provenance. Postprocessing identical reports cannot distinguish them. |
| 3 | Comparison → sameness | Erase S; multiple predicates for same C. |
| 4 | Sameness → negative witness | Erase witness; absent proof is not negative evidence. Conditional on witnessed inputs. |
| 5 | Witnessed relation → irreflexivity | Erase law; some relations cannot satisfy it. |
| 6 | Irreflexivity → apartness | Erase extra laws; not every fixed relation can be lifted. |
| 7 | Carrier/relation → composition | Erase operation; several operations possible, even without distinguishing structure. |
| 8 | Composition → unit | Erase unit designation; two-sided unit unique if present. FU partial. Free unitisation changes carrier. |
| 9 | Iteration → N/Z | Retain embedding and universal property. Absolute value loses sign. |
| 10 | Integer arithmetic → scalars | Retain field choice, embedding, analytic structure. Finite characteristic map from Z is not injective. |
| 11 | Operations/scalars → algebra | Erase package/laws; retain definitions and proof obligations. |
| 12 | Structured object → Aut | Aut is a derived observation, not a general inverse to the object. |
| 13 | Action → invariants | Invariants are an observation, not a lift; retain action. |
| 14 | Group → representation | Erase representation; many choices. Over C, fixed finite group and full character can recover representation iso-class, not an arbitrary group. |
| 15 | Algebra constraints → nonassociative product/form | Erase product; explicit rivals below. |
| 16 | Dimension/unit/form → specific Griess construction | Erase selecting data; no unique lift from coarse constraints. |
| 17 | Constructed algebra or VOA → Monster identification | Verify hypotheses of supplied identification. Keeping an isomorphism is not deriving it. |

Steps 12–14 are branches, not nested inclusions. A history record that
stores every commitment trivially recovers the history, not a derivation.

## Downward: invert the actual typed arrow

| F | U / precise boundary |
|---|---|
| R0 → R1: VOA → weight-two algebra | M identification from full Griess product is supplied. Full VOA reconstruction is separate. |
| R1 → R2: erase product, retain explicit action | Product not determined in general. A faithful retained M-action already encodes M as its image. |
| R2 → R3: erase action | Many actions; retain action receipt. Complex symmetric bilinear form gives orthogonal, not automatically unitary, symmetry. |
| R3 → R4: erase form/unit | No canonical global reconstruction without extra data. |
| R4 → R5: vector space → dimension | Standard space is a representative. Finite-dimensional iso-class over fixed field is recovered; extra structure is not. |
| R0 → R6: VOA → character | Graded dimensions and formal character with fixed grading shift encode each other. No collision proved in the specific moonshine VOA fibre. |
| R6 → R7: selected coefficient/arithmetic | Many series share a coefficient; cannot recover general series or decomposition. |
| G0 → G1: group → cardinality | Many group laws; order insufficient in general. |
| G0 → G2: group → character table | Separate branch, not from cardinality; no generic inverse. |
| G0 → G3: group → minimal faithful dimension | Separate branch; field fixed. One integer generally insufficient. |

R5 (ungraded dimension) → R6 (whole character) is not a forgetful map.

## Explicit nonassociative rivals at 196884

Over K = C let W = K^m, m ≥ 2, with standard nondegenerate symmetric
dot product B. Define J_m = K ⊕ W by
(a,u)*(b,v) = (ab+B(u,v), av+bu).
Unit (1,0), bilinear commutative product, nondegenerate associating
form H((a,u),(b,v)) = ab+B(u,v). Expanding either H(x*y,z) or
H(x,y*z) gives abc+cB(u,v)+aB(v,w)+bB(u,w).
Nonassociativity: (e1*e1)*e2=e2, e1*(e1*e2)=0.
Every orthogonal transformation of W extends to an automorphism.
Sign reversal forces common fixed space exactly K1 (all automorphisms
fix the unique unit). Rotations of a two-plane give infinitely many
distinct automorphisms: for t ∈ K the rational rotation
(1/(1+t²))·[[1−t², −2t], [2t, 1−t²]] on span{e1,e2} (identity on
the orthogonal complement) is orthogonal, and distinct t give
distinct rotations.
J_196883 therefore satisfies the stated dimension, unit, fixed line,
actual nonassociativity, commutativity and form but full Aut is not the
finite Monster. A finite signed-permutation subgroup acts faithfully
and irreducibly on W: sign changes isolate coordinates, permutations
span all coordinates. If finite FULL Aut is required, a new proof is owed.

A second inequivalent example at the same dimension is
J_98441 × J_98441, with componentwise product and sum form.
Independent sign flips and exchange of factors give exactly the
diagonal unit fixed line; it is nonassociative. Its left nucleus has
a nontrivial idempotent (1,0) across factors. In J_m the left nucleus
is exactly K1: the vector associator is B(u,v)w−B(v,w)u.
For u≠0 choose v with B(u,v)≠0 and nonzero w orthogonal to v.
Only 0,1 are scalar idempotents. Left-nuclear idempotence is invariant
under algebra isomorphism. The two products really are inequivalent.

This is an algebraic argument, not a kernel proof of the parametric
family. Small integer basis checks are separate. It establishes
nonselection for these explicit algebra constraints, not for every
informal step or additional Monster-specific axiom. It does not
settle VOA uniqueness.

## A finite-full-Aut rival: remove the remaining escape hatch

The preceding spin factor has infinite Aut. We can do better, at the
actual target dimension, without any external classification theorem.

Let n ≥ 3, K = C, E = K^n, e = (1,...,1), a(x) = sum(x_i)/n,
P(x) = x - a(x)e, W = ker(a), and B(u,v) = a(u⊙v), where ⊙ is
coordinatewise product. On E = Ke ⊕ W put, for k ∈ K,

  (ae+u) *_k (be+v) =
    (ab+B(u,v))e + av+bu+k P(u⊙v).

Take k=2. The unit is e. The product is bilinear and commutative.
H(x,y)=a(x⊙y) is nondegenerate and associating: expanding H(x*y,z)
gives abc+cB(u,v)+aB(v,w)+bB(u,w)+k a(u⊙v⊙w),
which is symmetric in x,y,z.

Actual nonassociativity: for u,v,w in W the associator has scalar
part zero and vector part

  (1-k²)(B(u,v)w - B(v,w)u).

Indeed at k=1 the product is coordinatewise and associative, so
the difference of the two iterated P-products is the negative of
the displayed B-term; each iterated P-product occurs with k².
Choose u=v=e1-e2 and w=e1+e2-2e3. Then B(u,v)=2/n and B(v,w)=0.
For k=2 the associator is -(6/n)w ≠ 0.

Aut is exactly S_n, not just a subgroup:
1. For x=ae+u, trace of multiplication L_x is n a. The W-block
   is a id_W + k T_u, where T_u(v)=P(u⊙v). The trace of T_u on W
   is zero: the whole-space P diag(u) has diagonal entries
   (1-1/n)u_i, sums to zero, and its image lies in W, so the
   induced quotient map on E/W is zero and the W-block trace
   equals the whole-space trace.
2. Every algebra automorphism fixes the unique unit, and conjugates
   L_x to L_{g(x)}. It therefore preserves a and W.
3. For u,v∈W, scalar and W projections of u*_k v recover B(u,v)
   and P(u⊙v) (divide the W projection by k≠0). An automorphism
   preserves both. It consequently preserves the reconstructed
   coordinatewise product *_1, using the same decomposition.
4. Automorphisms of coordinatewise K^n permute its primitive
   idempotents: these are exactly the individual coordinate
   vectors. Every coordinate permutation preserves the original
   *_k formula. Thus the two Aut groups coincide, S_n.

The common fixed space is Ke. The complementary W is a faithful
irreducible complex S_n-module: if a nonzero invariant subspace
contains a vector u∈W, some two coordinates differ; subtract its
transposed vector to obtain a nonzero multiple of e_i-e_j. Permuting
indices spans W. A permutation acting trivially on W and e is the
identity. The full Aut group is finite and, for n≥3, not simple
(the sign map has proper nontrivial kernel).

Parameter boundaries: the Aut identification holds for every
k≠0 (step 3 divides by k), so Aut *_k = S_n for all k≠0.
Associativity holds iff k=±1 for n≥3 (associator factor 1−k²;
k=1 is coordinatewise product, k=−1 its sign-flip conjugate).
k=0 is the spin factor above, with larger (infinite) Aut.
n=2 is associative for every k (dim W=1, associator vanishes)
though Aut = S_2 still holds for k≠0.
At n=196884, k=2, this gives a commutative, actually nonassociative,
unital complex algebra of that dimension with a nondegenerate
associating form, one-dimensional full-Aut fixed subspace, finite full
Aut, and faithful irreducible complement of dimension 196883.
Yet Aut is S_196884, not the supplied finite simple Monster.
No Monster-specific fusion law or minimum-faithful-dimension
requirement is claimed. This is a sharper countermodel for the
explicitly listed generic algebra and representation constraints,
not a proof about a stronger unformalised theory T. The parameter
k=2 is an admitted countermodel choice, not a selection rule.

A new U must therefore supply some demand separating the Griess
package from even this finite, irreducible symmetric-group rival.
Merely adding finiteness, irreducibility, dimension, the form, the
unit, or nonassociativity does not do it.

## Completion gate

For each edge record domain, codomain, equivalence, F, admissible fibre,
U (or no-lift/unknown), FU proof, UF proof or witnessed collision,
retained demand and residual cost. Compose only typed edges. Close
the demand when its decoder survives the composed F; close a reversible
construction only when both laws hold at every edge at the stated
equivalence level. Never certify U by importing the target and forgetting
it. The Monster selection and identification remain open.
