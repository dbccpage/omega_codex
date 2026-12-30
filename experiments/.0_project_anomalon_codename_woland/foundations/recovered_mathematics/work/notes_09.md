# Notes chunk 09 (foundations_v3.1.md 6723-14568)
Read in full. 98 claims, 113 section rows. Lean greps minimised: no existing decl matched the crown, poset, support-core or retention results; AlephIR/KernelCongruence.lean (ThetaFam) and Aleph/0.2.3.1.10.FiberDescentClassifier.lean:471 (quotient_descent_iff_and_unique) overlap FL162/FL168/FL171.

## Best ideas worth building
- Budget/language/evidence provenance of necessity: FL096 + FL130 (exact upset regions) + FL142 (wqo basis iff) + FL157 (support-core).
- Representation tax: crown n, 2n, 2^n (FL105/FL113), finite lattice minimum = |concept lattice| (FL143), shared-map poset |I/~| (FL132), theta-quotient search (FL115).
- Retention: FL164 (contain a minimal sufficient support = hit complements of maximal failures) with FL134 complementarity, FL160 isolated equivalence not a congruence.
- Acquisition quantifier lattice with avoidance countermodel (FL166, FL174); history non-identifiability (FL167, FL168).
- Partial preorder completion min classes = chromatic number (FL144(4)).

## Errors found (line)
- 9122-9130 Lean one_color_increase_of_identify is false (no nonadjacency) and its body nonsense; 14125-14128 fl157 stub has bogus absurd proof (self-flagged 14131).
- 9028 CM-L053 witness wrong: disjoint P4s give +1, P6 cannot reach chi 4 (the +2 claim itself is true via a bipartite 6-vertex graph merging two pairs to K4).
- 8934 FL120 instance fails from start 0: 10,12,16 need 5 steps (BFS); true only from start 1, contradicting CM-L068 start 0.
- 8845 FL095 "attack" wrong: antitonicity holds for all B1<=B2 (vacuously below feasibility).
- 11157 FL142 closed-upset claim false (chain (2^-n,1)); corrected 12695.
- 13758 {e2,e3} is not subsumed by {e1}; both minimal. 13750 area calls a conjunction 'disjunction'.
- 13899 "Delta2^0-complete" wrong for Sigma1 and Pi1 conjunction.
- 13934 F+Con(F) needs consistency hypothesis (F not proving not Con(F)).
- 13904, 13999 "iff" criteria (benchmark completeness, certificate composition) unjustified.
- 7010-7034 FL097 example has unique minimum, not ambiguity.

## Corrections to earlier documents (Inv004 claims)
- Flag iff uniqueness (FL082 text, 7524) refuted by K3; correct: triangle-free (FL106).
- FL111/FL141(3) projection claim refuted (FL157); FL112 Pareto antichains, FL123 K_max formula, FL124 intersection iff, FL127 cost formula, FL144(2) SCC chain, FL151 permutation bound n (true n-1), FL156 hitting set: all repaired.

## Hardest open / unsettled
- Complexity of minimum poset realization (GAP-L067); AND-OR hypergraph retention approximability; FL149 Pi^0_1/Pi^0_2 reductions only sketched.
- Four external papers (14356-14397) are model-generated, extraordinary, unverified: EXTERNAL only.
- Lean in 9084-9307, 11556-11941, 14087-14343 uncompiled; `lean` field left empty everywhere. Chunk-internal Python "CHECKED" results are the source's reports, except my reruns: M_2=2,M_3=6, strict-upper 3x3=4, inc/dbl BFS, FL121 cover counts (4/7 vs 6/7).
