# Alpha Engine Lean manifest

`AuthorityEffect: None.` Package `alpha_engine`, Lean 4.33.0, no mathlib.
No `sorry`, `admit`, `unsafe`, `partial`, or user `axiom`.

These theorems are about this package's Kernel, Phases, and Grades
types. They do not model Python `engine.py` and they are not a proved
equivalent of sealed `Derivation`. Lean `applyAuthorized` licenses one
Event, not a Python delta. `recordProposal` is identity on the regime;
the proposal argument is unused, so `proposal_record_leaves_regime` is
not a proposal-log. Granted `applyAuthorized` is `step?` on the
supplied Event; there is no uniqueness check.

Axiom reports from `lake build` of `AlphaEngine.lean` (2026-09-10):

| Theorem | Axioms |
| --- | --- |
| `Grades.representation_cannot_support_derivation` | none |
| `Grades.derivation_supports_representation` | none |
| `Grades.equal_grade_supports` | none |
| `Grades.supports_iff_rank_le` | none |
| `Grades.supports_trans` | none |
| `Kernel.supply_no_op` | `propext` |
| `Kernel.replay_nil` | `propext` |
| `Kernel.replay_supply_nil` | `propext` |
| `Kernel.admitDatum_mem` | `propext` |
| `Kernel.admitDatum_already_admitted` | `propext` |
| `Kernel.admitForm_zero` | `propext` |
| `Kernel.admitInst_unknown` | `propext` |
| `Kernel.admitInst_unknown_on_empty` | `propext` |
| `Kernel.admitInst_arity_mismatch` | `propext` |
| `Kernel.admitInst_args_oob` | `propext` |
| `Kernel.admitRuleAll_unknown` | `propext` |
| `Kernel.admitRuleAll_unknown_on_empty` | `propext` |
| `Kernel.impose_not_lt` | `propext` |
| `Kernel.impose_not_strict` | `propext` |
| `Kernel.impose_j_not_lt` | `propext` |
| `Kernel.impose_oob_on_empty` | `propext` |
| `Kernel.replay_cons` | `propext` |
| `Kernel.replay_singleton` | `propext` |
| `Kernel.replay_two` | `propext` |
| `Kernel.replay_short_two_data` | `propext` |
| `Kernel.replay_readmit_short` | `propext` |
| `Phases.proposal_record_leaves_regime` | none |
| `Phases.unauthorized_apply_eq_none` | `propext` |
| `Phases.authorized_supply_still_noop` | `propext` |
| `Phases.granted_applyAuthorized_eq_step?` | `propext` |
| `Branch.selected_sub_ties` | `propext`, `Quot.sound` |
| `Branch.fabricated_never_selected` | `propext`, `Quot.sound` |
| `Branch.branch_record_grade` | none |
| `Branch.branch_cannot_support_derivation` | none |
| `Branch.recordChoice_leaves_regime` | none |
| `Lift.attach_bd_self` | `propext` |
| `Lift.omega_is_boundary_after_attach` | `propext` |
| `Lift.attach_bd_other` | `propext` |
| `Lift.bsum_attach_of_not_mem` | `propext` |
| `Lift.d2_zero_new_cell` | `propext`, `Quot.sound` |
| `Lift.replay_single` | none |
| `Lift.replay_nil` | none |

The `Branch` and `Lift` rows (the reasoning upgrade, specs/SPEC_reasoning_upgrade.md)
were taken from the 2026-09-10 `lake build` of the restored `lean4/AlphaEngine/`
layout. All reports lie in `{propext, Quot.sound}`. These theorems
are about this package's types, not the sealed `Derivation` package.
The table was not regenerated in this run; a later `lake build` may
move individual reports. Do not regenerate this table under a live
injection.

## BoundedAgency and VerticalIntegration (2026-09-23)

`lake build` of this package, 2026-09-23 (Lean 4.33.0), exit 0. `AlphaEngine.lean` imports
`BoundedAgency` and `VerticalIntegration` and prints these reports:

| Theorem | Axioms |
| --- | --- |
| `X303BoundedAgency.viability_preservation` | `propext`, `Quot.sound` |
| `X303BoundedAgency.causal_action_selection_soundness` | `propext`, `Quot.sound` |
| `X303BoundedAgency.state_preservation_on_refusal` | `propext`, `Quot.sound` |
| `X303BoundedAgency.fuel_monotonicity` | `propext`, `Quot.sound` |
| `X303BoundedAgency.licensed_action_preserves_viability` | `propext`, `Quot.sound` |
| `X303BoundedAgency.zero_unilateral_authority` | `propext`, `Quot.sound` |
| `X310VerticalIntegration.end_to_end_commutation` | none |
| `X310VerticalIntegration.pipeline_preservation` | `propext`, `Quot.sound` |
| `X310VerticalIntegration.spacelike_non_signaling_preservation` | `propext` |
| `X310VerticalIntegration.refusal_pipeline_preservation` | `propext`, `Quot.sound` |
| `X310VerticalIntegration.codec_roundtrip_identity` | none |
| `X310VerticalIntegration.tvd_non_signaling_exact_zero` | `propext`, `Quot.sound` |
| `X310VerticalIntegration.arity_mismatch_not_wellFormed` | `propext` |
| `X310VerticalIntegration.grounding_firewall_soundness` | `propext`, `Quot.sound` |
| `X310VerticalIntegration.solve_primal_sound` | `propext` |
| `X310VerticalIntegration.solve_dual_sound` | `propext`, `Quot.sound` |
| `X310VerticalIntegration.farkas_duality_soundness` | `propext`, `Quot.sound` |

What these files are. They prove properties of simplified Lean models. They do not model or
verify the Python `code/agency.py` or `code/pipeline.py`.

- `BoundedAgency.License` and `VerticalIntegration.PipelineLicense` are unsigned records; any
  caller can construct one. `isLicensed` is a definition (action match, grounding, viability of
  the projection), so `licensed_action_preserves_viability` and
  `causal_action_selection_soundness` are projections of it. The authorization contract of this
  program is GAP-007's `BridgeLicense`.
- In `runVerticalPipeline`, the Stage 2 receipt (except `observerCount`), the Stage 5 receipt and
  the Stage 6 `candidateCount` and `utilityScore` are declared constants. `verifyReceiptChain`
  re-reads assigned fields; it is not an inter-stage validity check.
- `end_to_end_commutation`, `spacelike_non_signaling_preservation`, `readout1_readout2_comm` and
  `codec_roundtrip_identity` hold by `rfl` on disjoint record fields or identity functions.
- Repairs on 2026-09-23: `isWellFormedSubstrateBool` now checks instance arity
  (`arity_mismatch_not_wellFormed` is the regression case); `panelConsensusBool`, which ignored
  its formula, is renamed `panelQuorumBool` and documented as a size check;
  `solveLinearFeasibility` reads `isLe`, reports feasibility only for a checked witness
  (`solve_primal_sound`) and infeasibility only for a zero-coefficient `≥` row with positive
  right-hand side (`solve_dual_sound`), and refuses everything else; Stage 5 no longer calls
  `tmsRevise` and discards the result.
