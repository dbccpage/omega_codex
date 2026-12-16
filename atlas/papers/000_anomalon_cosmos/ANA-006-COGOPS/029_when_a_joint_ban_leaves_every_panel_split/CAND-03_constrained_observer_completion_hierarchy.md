# CAND-03 · Observer completion

DER-10608 registers the finite panel equivalence, tree agreement and explicit witnesses. Its only project import is `CognitiveWarfare.Source.AdaptiveQueries` (DER-10575). [Lean source](../../../../fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean) · [Axiom receipt](../../../../dag/derivations/cw_migration/evidence/lean_receipts/observer_completion_verification.json)

| Claim | Declaration | Exact scope |
|---|---|---|
| IDA-P01 | `panel_decodes_iff_covers_unresolved` | Finite list of cases, fixed list of total probes, default answer, stated decidable equalities. Decoder existence iff every initially tied target-distinct pair has a selected separator. |
| IDA-P02, P06 | `two_case_strict_vs_signedOff`, `per_fiber_panel_strictly_beats_global` | Concrete equality, availability and fibre tables. The broader mode and policy interpretations use additional solver terms. |
| IDA-P03 | `pair_covered_locally_yet_jointly_banned`, `pair_covered_mutation_probe2_eq_target_solvable` | Target (0,1,1); probes (0,1,0) and (0,0,1). Every legal joint choice leaves a split. Replacing probe two by the target removes the obstruction. |
| IDA-P04 | `adaptive_tree_factors_through_union_panel` | Agreement on allowed Boolean replies forces equal evaluation of a plan using only those queries. Reuses the upstream permission predicate and agreement theorem. |
| IDA-P05 | `four_world_tree_cost_two`, `four_world_panel_requires_all_three`, `four_world_union_vs_path_billing` | Decode the four bit-pair worlds at unit query cost. The displayed tree has worst-path cost 2; every decoding panel and tree support must include group, low and high. |
| IDA-P09 | `non_cartesian_joint_disjoint_same_full_marginals` | The two supports are disjoint and the possible values of each coordinate agree for every Boolean. The earlier theorem gave just one common value per coordinate. |

Path billing charges the maximum cost on any one path. Union billing charges each probe identity used anywhere once. The G/F/T argument compares a global fixed panel, a panel per initial fibre, and a sequential tree under both contracts. Legal, readable simultaneous unions and consistent unique identities are terms of the comparison. The six optimizer definitions and their general inequalities are outside the Lean declarations. Prerequisite unlocking (P07), partial targets (P08), duplicate-ID rejection, typed errors and the 16-probe exhaustive limit are Rust implementation claims. [Paper](../../../../../experiments/007_institutional_darkening/paper.md) · [Scoped test receipts](../../../../../experiments/007_institutional_darkening/receipts/promotion/README.md)
