# Chunk 03 notes: foundations_v2.md 7401-16222 (end of 005 through most of the 009 response)

All lines read. No Lean was built; "checked" below means checked by hand. Line numbers are v2.

## Worth building
- Pseudometric closure T_db (10129-10215, 11722-11738): d_b is the greatest pseudometric <= b, H_b = H_{d_b},
  exact intervals, d_b = max difference, and H_{b1}=H_{b2} iff d_{b1}=d_{b2} (11975). Cleanest complete unit.
- Fiberwise joint expansion (14271-14327, 16142): joint conservativity = nonempty compatible fibers,
  with the gluing premise stated. Pairwise does not give global (16189).
- Available-query obstruction (9903) with adaptive-vs-cover separation (9550): a refusal certificate.
- Restricted-coverage categories Cat_FP / Cat_BP (9497-9501).
- Collective separation criterion (16147). Aggregate observability ker W ∩ (D-D) and margin mu > 2 eta (16166).
- Sharp FSA bound n1+n2-2 (9519). Lean found only the n*m bound (PresentationDescent.lean:1091).

## Errors found here and not corrected within this range
1. 16178-16179 T_new_overlap(3): "J*_Q=0<J*_U iff Delta_q != empty" is false. U={0,1,2}, T1={0,1}, T2={0,2},
   q(1)=q(2): Delta_q = {q(1)} while J*_U=0. Repair: add "intersection of the T_b is empty". Also 16078.
2. 16152-16154 T_ctx_R (and 14032): "unique coarsest" fails when K holds contexts not built from O.
   O empty, K={[.],k}, d constant, d(k[a]) != d(k[b]): A x A preserves d and is coarser. Require K = generated contexts.
3. 16218: J* formula omits the minimisation over rho_b supported on T_b.
4. 14025 T_mc_cc converse uses not-chi_M, but L is not assumed to have negation.
5. 11787 CM_prop: arc propagation deletes nothing on the 2-colour triangle (row says it deletes 0 values).
6. 9551, 9564, 9595: "relation coherence" is not needed for T_gen equality; it concerns existence of f.
7. 14654: "= {0}" fails for empty D (D-D is empty); write "subset of {0}".
8. 14121 and 11839: "sparse O(|X|) basis" holds only for tree metrics (16197 (8) partly corrects).
9. 16085/16217: "(RF) implies image faithfulness" also needs (FP).
10. 16074: A = empty needs no extra condition once |H|>=2; the criterion already covers it.

## Refuted and corrected inside the range (kept with links)
5-state automaton -> 4 (8097). Saturation necessity (7902). No positive claim about x* (9702). State bound
necessary (9972). Raw-b interval exact (10066). K21 hierarchy (10249). Cl=C means inconsistent (12148).
Min-cost != min-card example (12279). Overlap-domain composition (12342). Disjointness iff (14237).
Pairwise separation (14349). Kleene observation congruence (14558). Differing-table provenance example (14435).

## Hardest open items
- K20/finite-to-untested warrant (7438); demand-relative part only is settled.
- K22 acquisition of conservativity witnesses and least sufficient language (12701).
- K23.3/.6/.7: isolation, faithful provenance capture, validator independence (16101-16121).
- K24: trusted verifier base and stage-to-carrier reflection (16121).

## Not settled / caveats
- LGGR I-IV statements (Lean/Python reports, Tag citations, lim^1) were not checked against the papers or repo
  beyond the two Lean declarations cited in claims. CM_c8_1..5 are sketches, not explicit structures.
- D4 (set-valued refinement) and T5c proof live outside this range.
- Range ends at 16222; the rest of the 009 response belongs to the next chunk.
- Lean search was name-based on decls_core.txt only.
