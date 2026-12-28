# Canonical Aleph references — 040_so_k_invariant_gauge_classification (Slice C, audited PR #1531 head `a209d5c4`; base main `3deaf5d7118b78a2363fbbbf427c6af3741238d1`)

AuthorityEffect: None. GenesisEffect: None. Append-ready snippet for `paper_claim_ledger.md`; manuscript/ledger not overwritten. Full rows: `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv` (1175 rows).

**Promotion policy (authoritative):** PROMOTED=26 crosswalk rows total (not 0, not 28; see `fm/lean/Aleph/Discovery/ProjectionObstruction/PROMOTION_POLICY.md`); PROMOTED rows in this snippet: 0.

**Correspondence kinds.** `exact`: verified Lean/check ref states the paper claim as stated (no missing hypotheses, not CONDITIONAL). `specialization`: verified ref proves a finite/restricted/diagonal/scalar fragment or the claim under extra hypotheses — the broader paper statement is NOT thereby proved. `conditional`: ASSUMED paper claim with a candidate ref; correspondence holds only modulo the listed missing hypotheses/Terms — candidate is NOT a verified ref. `thematic`: CONJECTURE/BLOCKED/REFUTED-without-countermodel or no candidate; any candidate shown is thematic only. A verified ref is integrated **only** in the `verified_ref` column of exact/specialization rows (incl. REFUTED rows with a kernel-checked countermodel). Status words: PROVED = kernel-checked Lean statement as scoped; CHECKED = finite/executable exact check; ASSUMED = imported/analytic Term, not Lean-proved; CONJECTURE = open, no proof claimed; REFUTED = countermodel/withdrawn as stated; BLOCKED = verification could not be completed (fence/fetch/aggregate), not a mathematical verdict.

Counts (42 paper claims): correspondence exact 0, specialization 2, conditional 18, thematic 22; verified_status PROVED 1, CHECKED 1, ASSUMED 32, CONJECTURE 1, REFUTED 1, BLOCKED 6. (Repair A: C3 downgraded to the crosswalk TSV — order_reversal is a predecessor name, 11.4 body unfetched.)

| claim_id | claim (ledger summary, verbatim) | verified | disposition | correspondence | verified_ref (module :: declaration) | candidate_ref_NOT_verified | missing_hypotheses | remaining_obligation |
|---|---|---|---|---|---|---|---|---|
| C1 | Local SO(k) rigidity; outer sum conditional on strong aggregation | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.1.PlanarRotationGauge;0.4.1.12.3.EdgeDecomposition :: so2_circle_const;gauge_of_unit_transitive;separable_of_prefix_split;quarterTurn_invariance_not_select (W2) [canonical Lean] | Euclidean stalks, full rotations, faithful homogeneous gauge, declared edge sum | general-k group-to-Euclidean bridge Mathlib-side |
| C2 | M-compatible gauge / unit-body correspondence | ASSUMED | CONDITIONAL | thematic |  |  | finite-dim, closed convex balanced absorbing bounded body | inherited from 030 |
| C3 | Order reversal admissible gauge classes | CHECKED | CONDITIONAL | specialization | 0.4.1.11.0.MaximalGaugeEndpoint :: greatest_monoid_least_gauge_class (W2);order_reversal predecessor [canonical Lean] |  | finite form | verify 11.4 |
| C4 | Maximal-symmetry native-norm endpoint | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.11.0.MaximalGaugeEndpoint :: direction_independence;gauge_proportional_of_split [canonical Lean] | all bounded endomorphisms, Hahn-Banach | Mathlib-side |
| C5 | Sphere-transitive action forces native norm up to scale | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.1.PlanarRotationGauge :: sphere_const_of_unit_transitive;gauge_of_unit_transitive [canonical Lean] | transitive action, invariance, faithfulness, homogeneity, unit split | instantiation |
| C6 | Compact-group Haar-average norm | ASSUMED | CONDITIONAL | thematic |  |  | compact group Haar | imported |
| C7 | Invariant orbit convex-hull construction | ASSUMED | CONDITIONAL | thematic |  |  | continuous compact action, bounded spanning seed | imported |
| C8 | Indexed directed-edge cochains, transport defect | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.0.0.IntegerCochains;0.4.1.1.0.CirculationBounds :: Cochain1;d0;d1;circulation_iff_divergence_free [canonical Lean] | general transports prose; identity transport finite | general transport carrier |
| C9 | Theorem3.1 local Euclidean gauge rigidity | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.1.PlanarRotationGauge :: so2_transitive_on_circle;so2_circle_const;quarterTurn_invariance_not_select (W2) [canonical Lean] | k>=2, Euclidean structure, full SO(k), faithful homogeneous; k=1 vacuous | general-k transitivity Mathlib-side |
| C10 | Theorem3.2 substitution into strong edgewise sum | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.3.EdgeDecomposition :: separable_of_prefix_split;edge_split_induction [canonical Lean] | local rigidity + explicit edgewise aggregation; outer sum not from rotations | weak splitting hypotheses |
| C11 | Flat primal quotient obstruction definition | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.2.CycleQuotient :: weightedCost;l1Cost [canonical Lean] | positive weights for faithfulness | exact optimizer certificate |
| C12 | Theorem4.2 mixed vector quotient duality and attainment | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.4.ClosureDualBound;0.4.1.1.0.CirculationBounds :: dual_witness_bound_from_minimizer;holder_weak_duality_divergence_free [canonical Lean] | finite-dim, positive weights, continuity qualification, Fenchel-Rockafellar | strong duality/attainment Mathlib-side; weak duality finite proved |
| C13 | Equal single-cycle circulation iff exact repair difference | PROVED | EXISTING_OWNER | specialization | 0.4.1.12.5.AnchoredCycle;0.4.1.12.2.CycleQuotient :: same_circulation_iff_difference_anchored;same_circulation_iff_anchored_coset;zero_circulation_iff_anchored [canonical Lean] |  | single cycle, identity transports; graph incidence instantiation prose | general graph incidence |
| C14 | Lemma5.1 normalized cycle quotient formula | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.2.CycleQuotient :: normalized_cycle_quotient;empty_cycle_circulation_zero (W2) [canonical Lean] | single cycle, local norm, unit weights, nonempty cycle | general gauge/native-norm identification |
| C15 | Weighted cycle bottleneck formula | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.2.CycleQuotient :: weighted_cycle_quotient;weighted_cycle_zero_weight_not_faithful (W2);weighted_quotient_faithful_needs_positive (W2) [canonical Lean] | positive weights; min-weight edge exists | general gauge identification |
| C16 | Theorem5.2 normalized triangle 2 vs sqrt2 | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.0.TriangleSeparation :: normalized_triangle_observer_separation;triangle_separation [canonical Lean] | common unit normalization, Euclidean structure, sqrt2 imported I7 | geometric interpretation prose; squared separation finite proved |
| C17 | Observer-class separation and dimension scaling | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.0.TriangleSeparation :: normalized_triangle_observer_separation [canonical Lean] | specified gauges, common normalization | no physical claim |
| C18 | Theorem6.1 mixed closure bound | ASSUMED | CONDITIONAL | conditional |  | 0.4.1.12.4.ClosureDualBound;0.4.1.0.0.IntegerCochains :: closure_repair_invariant_sub;closure_bound_from_minimizer;coboundary_nilpotent [canonical Lean] | finite complex d1d0=0, declared mixed norms, minimizer attainment supplied | concrete norm instantiation; infimum without minimizer |
| C19 | Observer passivity / network-sheaf connections | ASSUMED | CONDITIONAL | thematic |  |  | compatible quotient maps | interpretive |
| C20 | Legacy reflective-completion dependency | CONJECTURE | OPEN | thematic |  |  | PL-003-B | open |
| C21 | Euclidean stalk inner product declared with SO(k) | ASSUMED | CONDITIONAL | thematic |  |  | declared Euclidean representation | priced Term I2/I3 |
| C22 | Real scalars, continuous group, convex analysis imports | ASSUMED | CONDITIONAL | thematic |  |  | declared structures | priced Terms I1-I6 |
| C23 | Applied/physical vocabulary | BLOCKED | INVALID | thematic |  |  |  | no empirical claim |
| C24 | No authority effect | BLOCKED | DUPLICATE | thematic |  |  |  | AuthorityEffect None; not a theorem |
| C25 | Non-Abelian holonomy obstruction inequality | REFUTED | INVALID | thematic |  |  |  | remains withdrawn; do not formalize |
| C26 | Unqualified extreme-weight numerical stability | BLOCKED | INVALID | thematic |  |  |  | remains withdrawn |
| C27 | McLachlan trace-norm projection extension | BLOCKED | INVALID | thematic |  |  |  | remains withdrawn |
| P003-G1 | SO(k) invariance forces local Euclidean gauge (supplementary) | ASSUMED | DUPLICATE | conditional |  | 0.4.1.12.1.PlanarRotationGauge :: so2_circle_const [canonical Lean] | same as C9 | duplicate supplementary ID |
| P003-N1 | Exact edge-normalization dependence | ASSUMED | DUPLICATE | conditional |  | 0.4.1.12.3.EdgeDecomposition :: separable_of_prefix_split [canonical Lean] | same as C10 | duplicate supplementary ID |
| P003-D1 | Mixed l1(E;l2) quotient duality | ASSUMED | DUPLICATE | conditional |  | 0.4.1.12.4.ClosureDualBound :: dual_witness_bound_from_minimizer [canonical Lean] | same as C12 | duplicate supplementary ID |
| P003-T1 | Finite triangle-anomaly separation | ASSUMED | DUPLICATE | conditional |  | 0.4.1.12.0.TriangleSeparation :: normalized_triangle_observer_separation [canonical Lean] | same as C16 | duplicate supplementary ID |
| P003-C1 | Mixed closure bound (supplementary/packaging) | ASSUMED | DUPLICATE | conditional |  | 0.4.1.12.4.ClosureDualBound :: closure_bound_from_minimizer [canonical Lean] | same as C18 | duplicate supplementary ID |
| I1 | Imported structure price register entry | ASSUMED | CONDITIONAL | thematic |  |  | see ledger import register | priced Term; Mathlib-side boundary |
| I2 | Imported structure price register entry | ASSUMED | CONDITIONAL | thematic |  |  | see ledger import register | priced Term; Mathlib-side boundary |
| I3 | Imported structure price register entry | ASSUMED | CONDITIONAL | thematic |  |  | see ledger import register | priced Term; Mathlib-side boundary |
| I4 | Imported structure price register entry | ASSUMED | CONDITIONAL | thematic |  |  | see ledger import register | priced Term; Mathlib-side boundary |
| I5 | Imported structure price register entry | ASSUMED | CONDITIONAL | thematic |  |  | see ledger import register | priced Term; Mathlib-side boundary |
| I6 | Imported structure price register entry | ASSUMED | CONDITIONAL | thematic |  |  | see ledger import register | priced Term; Mathlib-side boundary |
| I7 | Imported structure price register entry | ASSUMED | CONDITIONAL | thematic |  |  | see ledger import register | priced Term; Mathlib-side boundary |
| I8 | Imported structure price register entry | ASSUMED | CONDITIONAL | thematic |  |  | see ledger import register | priced Term; Mathlib-side boundary |
| GS-002 | Packaging body-ID | BLOCKED | DUPLICATE | thematic |  |  |  |  |
| UTF-8-clean | Packaging hygiene | BLOCKED | DUPLICATE | thematic |  |  |  |  |

## Unresolved obligations — top list, exact statements (42 non-exact rows, priority order)

Statement = ledger claim summary verbatim; a specialization row is unresolved only for the broader paper statement, its finite fragment is proved/checked as scoped above.

1. **C20** [CONJECTURE/OPEN/thematic] Legacy reflective-completion dependency Missing: PL-003-B. Owed: open.
2. **C23** [BLOCKED/INVALID/thematic] Applied/physical vocabulary Owed: no empirical claim.
3. **C24** [BLOCKED/DUPLICATE/thematic] No authority effect Owed: AuthorityEffect None; not a theorem.
4. **C26** [BLOCKED/INVALID/thematic] Unqualified extreme-weight numerical stability Owed: remains withdrawn.
5. **C27** [BLOCKED/INVALID/thematic] McLachlan trace-norm projection extension Owed: remains withdrawn.
6. **GS-002** [BLOCKED/DUPLICATE/thematic] Packaging body-ID Countermodel: local mirror ledger+manuscript (discovery_po fetch 2026-12-13); current HEAD 3deaf5d7 ledger body unfetched (429 fence).
7. **UTF-8-clean** [BLOCKED/DUPLICATE/thematic] Packaging hygiene Countermodel: local mirror ledger+manuscript (discovery_po fetch 2026-12-13); current HEAD 3deaf5d7 ledger body unfetched (429 fence).
8. **C1** [ASSUMED/CONDITIONAL/conditional] Local SO(k) rigidity; outer sum conditional on strong aggregation Missing: Euclidean stalks, full rotations, faithful homogeneous gauge, declared edge sum. Owed: general-k group-to-Euclidean bridge Mathlib-side. Countermodel: finite C4 invariance does not select.
9. **C10** [ASSUMED/CONDITIONAL/conditional] Theorem3.2 substitution into strong edgewise sum Missing: local rigidity + explicit edgewise aggregation; outer sum not from rotations. Owed: weak splitting hypotheses. Countermodel: unequal weights not scalar (predecessor thm32).
10. **C11** [ASSUMED/CONDITIONAL/conditional] Flat primal quotient obstruction definition Missing: positive weights for faithfulness. Owed: exact optimizer certificate. Countermodel: zero weight collapses cost (W2).
11. **C12** [ASSUMED/CONDITIONAL/conditional] Theorem4.2 mixed vector quotient duality and attainment Missing: finite-dim, positive weights, continuity qualification, Fenchel-Rockafellar. Owed: strong duality/attainment Mathlib-side; weak duality finite proved.
12. **C14** [ASSUMED/CONDITIONAL/conditional] Lemma5.1 normalized cycle quotient formula Missing: single cycle, local norm, unit weights, nonempty cycle. Owed: general gauge/native-norm identification. Countermodel: empty cycle circulation only 0.
13. **C15** [ASSUMED/CONDITIONAL/conditional] Weighted cycle bottleneck formula Missing: positive weights; min-weight edge exists. Owed: general gauge identification. Countermodel: zero weight: nonzero circulation cost 0.
14. **C16** [ASSUMED/CONDITIONAL/conditional] Theorem5.2 normalized triangle 2 vs sqrt2 Missing: common unit normalization, Euclidean structure, sqrt2 imported I7. Owed: geometric interpretation prose; squared separation finite proved.
15. **C17** [ASSUMED/CONDITIONAL/conditional] Observer-class separation and dimension scaling Missing: specified gauges, common normalization. Owed: no physical claim.
16. **C18** [ASSUMED/CONDITIONAL/conditional] Theorem6.1 mixed closure bound Missing: finite complex d1d0=0, declared mixed norms, minimizer attainment supplied. Owed: concrete norm instantiation; infimum without minimizer.
17. **C19** [ASSUMED/CONDITIONAL/thematic] Observer passivity / network-sheaf connections Missing: compatible quotient maps. Owed: interpretive.
18. **C2** [ASSUMED/CONDITIONAL/thematic] M-compatible gauge / unit-body correspondence Missing: finite-dim, closed convex balanced absorbing bounded body. Owed: inherited from 030.
19. **C21** [ASSUMED/CONDITIONAL/thematic] Euclidean stalk inner product declared with SO(k) Missing: declared Euclidean representation. Owed: priced Term I2/I3.
20. **C22** [ASSUMED/CONDITIONAL/thematic] Real scalars, continuous group, convex analysis imports Missing: declared structures. Owed: priced Terms I1-I6.
21. **C4** [ASSUMED/CONDITIONAL/conditional] Maximal-symmetry native-norm endpoint Missing: all bounded endomorphisms, Hahn-Banach. Owed: Mathlib-side.
22. **C5** [ASSUMED/CONDITIONAL/conditional] Sphere-transitive action forces native norm up to scale Missing: transitive action, invariance, faithfulness, homogeneity, unit split. Owed: instantiation. Countermodel: axis gauge no unit split.
23. **C6** [ASSUMED/CONDITIONAL/thematic] Compact-group Haar-average norm Missing: compact group Haar. Owed: imported.
24. **C7** [ASSUMED/CONDITIONAL/thematic] Invariant orbit convex-hull construction Missing: continuous compact action, bounded spanning seed. Owed: imported.
25. **C8** [ASSUMED/CONDITIONAL/conditional] Indexed directed-edge cochains, transport defect Missing: general transports prose; identity transport finite. Owed: general transport carrier.
26. **C9** [ASSUMED/CONDITIONAL/conditional] Theorem3.1 local Euclidean gauge rigidity Missing: k>=2, Euclidean structure, full SO(k), faithful homogeneous; k=1 vacuous. Owed: general-k transitivity Mathlib-side. Countermodel: l1/max C4-invariant; k=1 gauges iabs vs 2iabs.
27. **I1** [ASSUMED/CONDITIONAL/thematic] Imported structure price register entry Missing: see ledger import register. Owed: priced Term; Mathlib-side boundary.
28. **I2** [ASSUMED/CONDITIONAL/thematic] Imported structure price register entry Missing: see ledger import register. Owed: priced Term; Mathlib-side boundary.
29. **I3** [ASSUMED/CONDITIONAL/thematic] Imported structure price register entry Missing: see ledger import register. Owed: priced Term; Mathlib-side boundary.
30. **I4** [ASSUMED/CONDITIONAL/thematic] Imported structure price register entry Missing: see ledger import register. Owed: priced Term; Mathlib-side boundary.
31. **I5** [ASSUMED/CONDITIONAL/thematic] Imported structure price register entry Missing: see ledger import register. Owed: priced Term; Mathlib-side boundary.
32. **I6** [ASSUMED/CONDITIONAL/thematic] Imported structure price register entry Missing: see ledger import register. Owed: priced Term; Mathlib-side boundary.
33. **I7** [ASSUMED/CONDITIONAL/thematic] Imported structure price register entry Missing: see ledger import register. Owed: priced Term; Mathlib-side boundary.
34. **I8** [ASSUMED/CONDITIONAL/thematic] Imported structure price register entry Missing: see ledger import register. Owed: priced Term; Mathlib-side boundary.
35. **P003-C1** [ASSUMED/DUPLICATE/conditional] Mixed closure bound (supplementary/packaging) Missing: same as C18. Owed: duplicate supplementary ID.
36. **P003-D1** [ASSUMED/DUPLICATE/conditional] Mixed l1(E;l2) quotient duality Missing: same as C12. Owed: duplicate supplementary ID.
37. **P003-G1** [ASSUMED/DUPLICATE/conditional] SO(k) invariance forces local Euclidean gauge (supplementary) Missing: same as C9. Owed: duplicate supplementary ID.
38. **P003-N1** [ASSUMED/DUPLICATE/conditional] Exact edge-normalization dependence Missing: same as C10. Owed: duplicate supplementary ID.
39. **P003-T1** [ASSUMED/DUPLICATE/conditional] Finite triangle-anomaly separation Missing: same as C16. Owed: duplicate supplementary ID.
40. **C13** [PROVED/EXISTING_OWNER/specialization] Equal single-cycle circulation iff exact repair difference Missing: single cycle, identity transports; graph incidence instantiation prose. Owed: general graph incidence.
41. **C3** [CHECKED/CONDITIONAL/specialization] Order reversal admissible gauge classes Missing: finite form. Owed: verify 11.4.
42. **C25** [REFUTED/INVALID/thematic] Non-Abelian holonomy obstruction inequality Owed: remains withdrawn; do not formalize. Countermodel: counterexample per ledger; excised v2.0.0.
