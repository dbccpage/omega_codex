# Reference repair audit — PR #1593 review repair, 2026-12-24

Base `2fea28bcf7033ee8da070fc86c1314f3aad1f132`, reviewed head
`a6ae116f1daad6a28034442cce21e3fe2b293867`. Merge order: #1584 merges
before #1593; after #1584 lands, re-run `update_references.py` against
the new main and regenerate this audit and the receipt. No claim
statement, status, evidence grade, or DAG topology was changed.

## Count reconciliation (3,766 vs 3,769)

3,766 reference-changed files + 3 new tooling files
(`update_references.py`, `test_fixture.sh`, `REFERENCE_UPDATE_RECEIPT.md`)
= 3,769 files in the applied tree. Of those, 3,754 landed on the PR
branch and 15 oversized files remain staged (connector ceiling:
4.35 MB pushed OK, 5,321,053 B returned HTTP 413; no local git push
route exists in the repair environment — `git push --dry-run` fails
with no credentials). The verification dry-run was performed on the
full applied tree including the 15 staged files; it does not certify
the exact landed PR tree. The 15 staged files are listed in the
receipt; Jeremy lands them locally with the deterministic tool.

## Evidence-class recount of 104,852 rewrites

Recomputed mechanically from the three apply ledgers against the
exact-rename map (534,839 records). Only EXACT_RENAME is individually
witnessed; directory agreement is inference, not proof of the
individual mapping.

| class | count |
|---|---:|
| EXACT_RENAME | 85,912 |
| EXACT_RENAME chain to other existing target | 4 |
| INFERRED_DIR_PREFIX_OR_VOTE | 11,773 |
| INFERRED_ANCESTOR_REBASE | 7,163 |
| CONTENT_MATCH (claimed by tool) | 0 |
| UNRESOLVED (retained in place) | 302,880 |

66,012 of the rewrites were in generated artifacts direct-edited
because their generators are missing or fenced (below); those
artifacts are temporarily maintained snapshots, not regeneration-
verified. `update_references.py` now labels every rewrite with its
evidence class; the earlier receipt language calling directory-vote
a "proof" is withdrawn.

## Historical execution evidence restored (P0)

The original pass rewrote historical execution records (e.g.
`dag/derivations/09_information/der_9128/evidence/execution_spine.txt`,
`der_9126/helper_port/spine_execution.txt`,
`f2_reconciliation/evidence/spine_execution.txt`), contradicting the
receipt claim that historical/provenance material was retained
verbatim. 112 files are restored byte-identical to base in
this repair: every changed path containing `execution`, the one
changed `.log`, and the 36 hash-bound receipts below whose
rewritten source fails its recorded digest. Their current relocated
targets, where known, are recorded in the apply ledgers, not by
editing the historical record. `update_references.py` now classifies
execution/evidence/verification/manifest/SHA-256-bound files and
`.log` files as HISTORICAL_RETAINED, and the fixture covers
execution logs, evidence receipts, hash-bound lines, evidence-class
labels, and idempotence.

Restored files:

- `dag/derivations/03_finite_obstruction/gravity/evidence/box_regge_action_lean.json`
- `dag/derivations/03_finite_obstruction/reconstruction_certificate/evidence/execution/atlas_initial_missing_anchor.txt`
- `dag/derivations/03_finite_obstruction/reconstruction_certificate/evidence/execution/checks.json`
- `dag/derivations/03_finite_obstruction/reconstruction_certificate/evidence/execution/lean_build.txt`
- `dag/derivations/03_finite_obstruction/reconstruction_certificate/evidence/execution/lean_census.txt`
- `dag/derivations/03_finite_obstruction/reconstruction_certificate/evidence/execution/lean_verify.txt`
- `dag/derivations/03_finite_obstruction/reconstruction_certificate/evidence/execution/required_gates.json`
- `dag/derivations/03_finite_obstruction/reconstruction_certificate/evidence/execution/required_gates_initial.json`
- `dag/derivations/03_finite_obstruction/transport_identifiability/evidence/execution/atlas_initial_missing_assignment.txt`
- `dag/derivations/03_finite_obstruction/transport_identifiability/evidence/execution/checks.json`
- `dag/derivations/03_finite_obstruction/transport_identifiability/evidence/execution/lake_build.txt`
- `dag/derivations/03_finite_obstruction/transport_identifiability/evidence/execution/lean_census.txt`
- `dag/derivations/03_finite_obstruction/transport_identifiability/evidence/execution/lean_verify.txt`
- `dag/derivations/06_wdp/lggr_cochain_recovery/execution/dag_validation_first.txt`
- `dag/derivations/06_wdp/lggr_cochain_recovery/execution/dag_validation_second.txt`
- `dag/derivations/06_wdp/lggr_cochain_recovery/execution/draft_CochainRecovery.txt`
- `dag/derivations/06_wdp/lggr_cochain_recovery/execution/source_custody_check.json`
- `dag/derivations/06_wdp/lggr_cochain_recovery/execution/summary.json`
- `dag/derivations/06_wdp/lggr_transport_recovery/execution/summary.json`
- `dag/derivations/06_wdp/tfq_0628_wdp_gb03_source25_pair_transport_and_partial_execution.md`
- `dag/derivations/08_spine/obligation_derivations/evidence/BoxSubdivision.json`
- `dag/derivations/08_spine/obligation_derivations/evidence/CyclotomicCharts.json`
- `dag/derivations/08_spine/obligation_derivations/evidence/ModularDigons.json`
- `dag/derivations/08_spine/obligation_derivations/evidence/PeelCandidateBounds.json`
- `dag/derivations/09_information/der_9101/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9101/evidence/pre_integration_execution.json`
- `dag/derivations/09_information/der_9101/evidence/pre_second_integration_execution.json`
- `dag/derivations/09_information/der_9102/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9103/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9103/evidence/pre_signed_numerical_execution.json`
- `dag/derivations/09_information/der_9104/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9105/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9106/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9107/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9108/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9109/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9110/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9111/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9112/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9113/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9114/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9115/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9116/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9117/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9118/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9119/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9120/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9121/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9122/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9124/evidence/lean.json`
- `dag/derivations/09_information/der_9124/evidence/numerical_execution.json`
- `dag/derivations/09_information/der_9126/helper_port/spine_execution.txt`
- `dag/derivations/09_information/der_9127/evidence/atlas_registration_failure_execution.txt`
- `dag/derivations/09_information/der_9127/evidence/lake_execution.txt`
- `dag/derivations/09_information/der_9127/evidence/spine_execution.txt`
- `dag/derivations/09_information/der_9128/evidence/execution_lake.txt`
- `dag/derivations/09_information/der_9128/evidence/execution_spine.txt`
- `dag/derivations/09_information/der_9129/evidence/execution_lake.txt`
- `dag/derivations/09_information/der_9129/evidence/execution_spine.txt`
- `dag/derivations/09_information/f2_fundamental_calculus/execution/integration-lake-build.txt`
- `dag/derivations/09_information/f2_interval_registration/evidence/execution.txt`
- `dag/derivations/09_information/f2_interval_registration/evidence/execution_cd70.txt`
- `dag/derivations/09_information/f2_interval_registration/evidence/review_execution.txt`
- `dag/derivations/09_information/f2_reconciliation/evidence/spine_execution.txt`
- `dag/derivations/09_information/lggr_carrier_recovery/execution/before-input-pins-manifest.json`
- `dag/derivations/09_information/lggr_carrier_recovery/execution/first-success-manifest.json`
- `dag/derivations/09_information/lggr_carrier_recovery/execution/gated-before-input-pins.json`
- `dag/derivations/09_information/lggr_carrier_recovery/execution/gated-first-failure.json`
- `dag/derivations/09_information/lggr_detector_recovery/execution/recovery-second.log.txt`
- `dag/derivations/09_information/lggr_i_p2_synthetic_figures/execution/p2-render-final.txt`
- `dag/derivations/09_information/lggr_i_p2_synthetic_figures/execution/p2-render-first.txt`
- `dag/derivations/09_information/lggr_i_p2_synthetic_figures/execution/p2-render-second.txt`
- `dag/derivations/09_information/lggr_i_p3_reference_engine/api_inventory.json`
- `dag/derivations/09_information/lggr_i_p3_reference_engine/execution/inventory_driver.py.txt`
- `dag/derivations/09_information/lggr_minimax_recovery/execution/first-failed.txt`
- `dag/derivations/09_information/lggr_minimax_recovery/execution/gated-first-failed.json`
- `dag/derivations/09_information/lggr_minimax_recovery/execution/rational-first-failed.txt`
- `dag/derivations/09_information/lggr_minimax_recovery/execution/second-failed.txt`
- `dag/derivations/09_information/lggr_rational_duality/execution/atlas-first-failed.txt`
- `dag/derivations/09_information/lggr_rational_duality/execution/audit-first-failed.txt`
- `dag/derivations/09_information/lggr_rational_duality/execution/first-failed.txt`
- `dag/derivations/09_information/lggr_semantic_recovery/execution/preintegration-catalog-failure.txt`
- `dag/derivations/09_information/no_signalling_core/evidence/lean.json`
- `dag/derivations/09_information/scalar_walk_no_mixing/evidence/lean.json`
- `dag/derivations/10_finite_qm_core/born_observer/evidence/lean.json`
- `dag/derivations/10_finite_qm_core/phase_kernels/qi_matrix_cayley/evidence/lean.json`
- `dag/derivations/integration/agent2_grade_one_remaining/RegimeControls.json`
- `dag/derivations/integration/agent2_grade_one_remaining/math_layout/RegimeControls.json`
- `dag/derivations/integration/agent2_grade_one_remaining/math_pascal_layout/RegimeControls.json`
- `dag/derivations/integration/agent3_grade_one/FiniteGateObligations.json`
- `dag/derivations/integration/agent3_grade_one_completion/ConstructiveBounds.json`
- `dag/derivations/integration/agent3_grade_one_completion/FiniteQuantumModels.json`
- `dag/derivations/integration/agent3_grade_one_fixtures/BudgetGate.json`
- `dag/derivations/integration/agent4_grade_two_genesis/GenesisResults.json`
- `dag/derivations/integration/agent4_source_readouts/SourceReadouts.json`
- `dag/derivations/integration/grade2_agent2/AgentTwo.json`
- `dag/derivations/integration/grade2_agent3/RouteBridges.json`
- `dag/derivations/integration/grade2_agent4/QuantumReadouts.json`
- `dag/derivations/integration/grade_one_agent_1/paired/GradeOneQuantum.json`
- `dag/derivations/integration/grade_one_agent_4/FiniteRecoveryChecks.json`
- `dag/derivations/integration/grade_two_agent_5/FiniteEvidence.json`
- `dag/derivations/integration/next_50_easy/evidence/GuardedReadouts.json`
- `dag/derivations/integration/next_50_easy/evidence/ProjectorSectors.json`
- `dag/derivations/integration/next_50_easy/evidence/source_layout/GuardedReadouts.json`
- `dag/derivations/integration/next_50_easy/evidence/source_layout/ProjectorSectors.json`
- `dag/derivations/integration/parallel_50_4305_4354/RecoveredStructures.json`
- `dag/derivations/integration/ready_intake_25/verified_results.json`
- `dag/derivations/integration/ready_intake_25/verified_results.tfqm-workspace.json`
- `dag/derivations/integration/verification/aleph_wave2/admission_replay.json`
- `dag/derivations/integration/verification/aleph_wave2/internal_metatheory.json`
- `dag/derivations/integration/verification/aleph_wave2/regime_controls.json`
- `dag/derivations/tfqm/derivations/evidence/quality/code_2026_10_26/hosted_governance_bootstrap_40361237504.log`
## Idempotence (second dry-run, repaired applied tree)

First repair dry-run (`--allow-dirty --include-generated`): 17 files
would change — 16 restored hash-bound receipts whose filenames do not
match the historical pattern, plus the fixture's synthetic paths.
The tool now treats any file containing a `source_sha256` binding,
and its own tool/fixture, as historical regardless of filename.
Re-run result is recorded in the PR description receipt.
