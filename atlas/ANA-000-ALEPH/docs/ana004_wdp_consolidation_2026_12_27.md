# ANA-004-WDP final consolidation into ANA-000-ALEPH — accounting record (2026-12-27)

AuthorityEffect: None. `certified_implies_authorized: false`.

Phase 2 base: `main` at `8ea21e31ae1af5da80dbd84dad4ec194721de2f7`
(post PR #1749 and post `consol-atlas-10`). The Phase 2 branch was cut
from the next `main` head, `0973038aee5959cc2970e456910c20122c3eb703`
(PR #1758); the delta `8ea21e31..0973038a` touches no
`atlas/ANA-004-WDP/` or `atlas/ANA-000-ALEPH/` path (verified by diff),
so the accounting below is unchanged. This record accounts for
every file of `atlas/ANA-004-WDP` at that base, for the Phase 1 source
`experiments/wd2_standalone/`, and for Jeremy's intervening
restructuring of the ANA-004 tree. Relationship and verification
status are separate throughout: a move is custody, not a new
verification of the moved content.

## Phase 1 — `experiments/wd2_standalone/` → ANA-004-WDP (11 files, byte-identical; PR #1749, merged)

The commission's pinned source commit
`7b4c95f8fff2d0a0525b587f1d5224dee40ad1fa` has a blob-identical
`experiments/wd2_standalone/` tree to `main` at the Phase 1 base
(11/11 blobs equal, verified before the move), so there is no delta to
report. Destination, per ANA-004's own structure: ANA-004 `README.md`,
`docs/README.md`, and `docs/01_substantiated/README.md` all name
`docs/03_deletion_and_archive/source_archive/wd2_standalone/` as the
Quadrant 3 home of the standalone WD2 evidence edition; that path did
not exist in the tree (the wider `docs/03_deletion_and_archive/` folder
had been retired on 2026-12-25, see `migration_ledger.md` §4b), and the
package had never been byte-present in ANA-004 (0/11 blobs found in the
ANA-004 tree; the only shared blob is `code/deposit_paths.py`, the
deposit template also used by 17 other atlas packages). All 11 files
were moved byte-identical to that destination, plus one new file, the
evidence-edition `README.md` at the destination, which makes the three
pointing links resolve and carries the move record and Lean census:

- Declaration census for `FiniteDistinction.lean`: all 10 declarations
  occur in the canonical owner
  `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean` (55 declarations),
  statement-checked for the declarations present in both files. The
  further `Wd2.*` names in the package ledger live in that superset;
  per the package's own change log they are not Lean theorems of the
  standalone package. Canonical ownership does not move.
- Checks at the Phase 1 location: Python `code/tests/test_proved_rows.py`
  3/3 pass; `FiniteDistinction.lean` + `Census.lean` elaborate under
  `leanprover/lean4:v4.35.0` (exit 0). Census axiom footprint of the
  standalone edition: `related_refl` [propext, Classical.choice,
  Quot.sound]; `related_symm`, `related_trans`, `related_mono`
  [propext, Quot.sound]; `related_stable`, `sharp_m5_bound` none.
  This footprint is the standalone edition's own; it is not the
  canonical owner's footprint and no claim is transferred.

## Intervening restructuring — Jeremy's `consol-atlas-10` (commit `8faf768637`, 2026-12-27 19:06 ET)

Before Phase 2 was pushed, Jeremy flattened the ANA-004 tree on
`main` in his own commit `8faf768637` ("consol-atlas-10"): 86 R100
(byte-identical) renames collapsing `docs/01_substantiated/*`,
`docs/02_requiring_derivation/*`, and
`docs/04_roadmap_and_gaps/genesis_bridge_register.md` into `docs/*`,
and `lean4/WitnessedDifference/*` (12 files) into `lean4/*`. Two
README/index files were deleted deliberately in that commit and are
**not** Phase 2 moves and are **not** resurrected by Phase 2:

- `atlas/ANA-004-WDP/docs/README.md` at blob `b042ddcd` (the old
  quadrant index README);
- `atlas/ANA-004-WDP/docs/02_requiring_derivation/README.md` at blob
  `8c951cc3`.

The former `docs/01_substantiated/README.md` content (blob `3bcee761`)
survives as the rewritten `docs/README.md` in the flattened tree and
is one of the 128 Phase 2 moves below. Phase 2 was therefore rebuilt
on the flattened tree: the original Phase 2 package (130 files, old
quadrant structure) was superseded, not pushed.

## Phase 2 — all of ANA-004-WDP → `archive_historical/ANA-004-WDP/` (128 files, byte-identical)

Every file of `atlas/ANA-004-WDP` at the Phase 2 base (116 retained
files + 11 Phase 1 moves + 1 Phase 1 README = 128) was moved
byte-identical under
`atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/`, preserving the
flattened internal structure exactly (top level 4, `docs/` 96,
`lean4/` 12, `scripts/` 16 — the `docs/` count includes the Phase 1
Quadrant 3 subtree of 12). Blob identity was verified mechanically for
all 128 files (old blob = new blob, 0 mismatches), and
`atlas/ANA-004-WDP/` no longer exists. No file was edited, and no
credit, attribution, or license file was removed: the tree contains
no standalone license file (the package change log records that text
and launcher licenses were preserved inside the package's own files,
which move unmodified).

Checks at the final archive location (this pass): the WD2 package's
Python `code/tests/test_proved_rows.py` passes 3/3 run from
`archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/`.

What was already consolidated before this pass is not redone:
`migration_ledger.md` §4 accounts the earlier 431-file ANA-004 state
(313 retired with dispositions, 7 Lean files transferred to
`fm/lean/Math/WitnessedDifference/`), and `paper.md` Part X /
`paper_claim_ledger.md` Part X (PR #1584) record the absorption of the
WDP claim families (`GEN-WDP-01`…`GEN-WDP-75`, `WD2-L1`,
`WD2-T1`…`WD2-T6`) with canonical `fm/lean` owners. This pass changes
custody of the retained downstream tree only. The moved claim ledger
self-describes a canonical 154-row register; a mechanical count of
ID-led table rows in the moved file gives 316 (the file carries both
the canonical register and its reproduction table). Both numbers are
the source's own; no row was renumbered or edited.

### Residuals and fences

- The 12 `lean4/*.lean` files are the dated, Mathlib-backed downstream
  edition (ANA-004 README, Toolchain Fence), flattened from
  `lean4/WitnessedDifference/` by `consol-atlas-10`. They are archived
  as-is; they were not built in this pass (legacy Mathlib build,
  outside routine slice verification), and they do not enter the
  zero-Mathlib canonical trees. Their build state is exactly what it
  was at the base.
- The 16 `scripts/` are retained reference scripts. At the earlier
  base, three spot-checked scripts do not run as shipped
  (`verify_source_provenance.py`: `source_provenance.json` absent from
  the tree; `check_paper_contract.py`: `paper_contract` module absent;
  `verify_finite_derivations.py`: requires a Lean 4.33.1 binary path).
  That state is unchanged by the move and is recorded, not repaired.
- Relative links that escape the moved tree (340 `../` link
  occurrences in 61 files, counted mechanically on the flattened tree)
  were written for the folder's old depth at `atlas/ANA-004-WDP/` and
  no longer resolve at the archive depth. Links inside the tree are
  unaffected. Repairing the escaping links is an editorial pass over
  the moved files and was not done here, so the moves stay
  byte-identical; the old-to-new prefix mapping is mechanical:
  `atlas/ANA-004-WDP/` →
  `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/`.
- Historical text inside ANA-000 `paper.md` Part X and the Part X
  ledger correspondence names `atlas/ANA-004-WDP/...` paths as they
  stood at PR #1584. Those records are left as written; the
  consolidation section appended to `paper.md` and
  `paper_claim_ledger.md` in this pass supersedes them for custody
  location only, not for any claim status.

## Full file accounting (Phase 2, 128 files; Phase 1 files are the `docs/03_deletion_and_archive/` rows)

| Source (Phase 2 base, `main` `8ea21e31` / branch cut at `0973038a`) | Blob (short) | Destination |
| --- | --- | --- |
| `atlas/ANA-004-WDP/README.md` | `1c0277ec8dd1` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/README.md` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/Census.lean` | `f6d72e10d9f6` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/Census.lean` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/FiniteDistinction.lean` | `6cb73648be10` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/FiniteDistinction.lean` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/README.md` | `25b59435ddfd` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/README.md` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/deposit_paths.py` | `59bb61c870de` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/deposit_paths.py` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/finite_distinction.py` | `d77414723329` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/finite_distinction.py` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/tests/test_proved_rows.py` | `12ab007a080e` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/tests/test_proved_rows.py` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/wd2_change_log.md` | `c6a85cab3b62` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/wd2_change_log.md` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/wd2_claim_ledger.md` | `616e237e8e21` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/wd2_claim_ledger.md` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/wd2_finite_distinction_carriers.md` | `1ad1545e59c8` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/wd2_finite_distinction_carriers.md` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md` | `e207c1d7ca62` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/witnessed_reasoning_calculus.md` | `acf379736378` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/witnessed_reasoning_calculus.md` |
| `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/witnessed_reasoning_execution.md` | `9845d93e7e52` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/witnessed_reasoning_execution.md` |
| `atlas/ANA-004-WDP/docs/README.md` | `3bcee7616573` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/README.md` |
| `atlas/ANA-004-WDP/docs/WDP_DERIVATION_DAG.md` | `71236e35ee9d` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/WDP_DERIVATION_DAG.md` |
| `atlas/ANA-004-WDP/docs/additive_tensor_completion_derivation.md` | `86b0235ed274` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/additive_tensor_completion_derivation.md` |
| `atlas/ANA-004-WDP/docs/admission_execution_refinement.md` | `2e6edb0b6d3c` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/admission_execution_refinement.md` |
| `atlas/ANA-004-WDP/docs/affine_thickening_conjecture.md` | `498b9b534292` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/affine_thickening_conjecture.md` |
| `atlas/ANA-004-WDP/docs/antibody_transfer_and_amortization.md` | `be352b59c4b1` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/antibody_transfer_and_amortization.md` |
| `atlas/ANA-004-WDP/docs/certified_preserver_derivation.md` | `0cf2294c6b93` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/certified_preserver_derivation.md` |
| `atlas/ANA-004-WDP/docs/certified_progress_proof_and_evidence.md` | `828cadae6724` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/certified_progress_proof_and_evidence.md` |
| `atlas/ANA-004-WDP/docs/ch18_o01_q2_reconstruction_package.md` | `c370d9906a2c` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/ch18_o01_q2_reconstruction_package.md` |
| `atlas/ANA-004-WDP/docs/ch19_o01_sensor_repair.md` | `722c55926036` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/ch19_o01_sensor_repair.md` |
| `atlas/ANA-004-WDP/docs/ch19_o02_composition_admission.md` | `6cb9abcbf543` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/ch19_o02_composition_admission.md` |
| `atlas/ANA-004-WDP/docs/ch19_o03_phase_readout.md` | `5357992b4227` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/ch19_o03_phase_readout.md` |
| `atlas/ANA-004-WDP/docs/coda_component_source_index.md` | `c518390398bc` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/coda_component_source_index.md` |
| `atlas/ANA-004-WDP/docs/coda_mathematical_decomposition.md` | `912f4d469be2` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/coda_mathematical_decomposition.md` |
| `atlas/ANA-004-WDP/docs/coda_prime_integration.md` | `866cf8ff5d45` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/coda_prime_integration.md` |
| `atlas/ANA-004-WDP/docs/complex_tensor_balancing.md` | `64873980887c` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/complex_tensor_balancing.md` |
| `atlas/ANA-004-WDP/docs/consolidation_validation.md` | `0b82447e95c0` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/consolidation_validation.md` |
| `atlas/ANA-004-WDP/docs/contents.md` | `92312d825547` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/contents.md` |
| `atlas/ANA-004-WDP/docs/cs_q_presentation_completion.md` | `8f5190ef9f03` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/cs_q_presentation_completion.md` |
| `atlas/ANA-004-WDP/docs/current_claim_evidence.md` | `49f885929cea` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/current_claim_evidence.md` |
| `atlas/ANA-004-WDP/docs/dagger_observer_pairing_derivation.md` | `9977cd38ab28` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/dagger_observer_pairing_derivation.md` |
| `atlas/ANA-004-WDP/docs/ddc_integration.md` | `46ac8e4ade50` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/ddc_integration.md` |
| `atlas/ANA-004-WDP/docs/derivation_evidence.md` | `99ba0f8bd9a7` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/derivation_evidence.md` |
| `atlas/ANA-004-WDP/docs/derivation_review.md` | `c50f2072696a` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/derivation_review.md` |
| `atlas/ANA-004-WDP/docs/derivations readme.md` | `56a0a7645cf3` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/derivations readme.md` |
| `atlas/ANA-004-WDP/docs/dyadic_refinement_and_duality.md` | `a3150942222e` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/dyadic_refinement_and_duality.md` |
| `atlas/ANA-004-WDP/docs/executable_reasoning_execution.md` | `067fc62759e3` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/executable_reasoning_execution.md` |
| `atlas/ANA-004-WDP/docs/executable_reasoning_refinement.md` | `2d5e8172bb5e` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/executable_reasoning_refinement.md` |
| `atlas/ANA-004-WDP/docs/faithful_representation_and_relative_completeness.md` | `f26f26c97fed` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/faithful_representation_and_relative_completeness.md` |
| `atlas/ANA-004-WDP/docs/finite_hermitianization_derivation.md` | `9733b166fe49` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/finite_hermitianization_derivation.md` |
| `atlas/ANA-004-WDP/docs/finite_process_composition_derivation.md` | `4baa0aeee244` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/finite_process_composition_derivation.md` |
| `atlas/ANA-004-WDP/docs/finite_state_effect_readout_derivation.md` | `8d485ac79402` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/finite_state_effect_readout_derivation.md` |
| `atlas/ANA-004-WDP/docs/five_outstanding_derivations.md` | `59e0b229abf5` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/five_outstanding_derivations.md` |
| `atlas/ANA-004-WDP/docs/four_source_inventory.md` | `b6decec2b82f` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/four_source_inventory.md` |
| `atlas/ANA-004-WDP/docs/gauge_result_refinement.md` | `b9b365cbeacc` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/gauge_result_refinement.md` |
| `atlas/ANA-004-WDP/docs/gen_wdp_o01_admission_floor.md` | `9b58b2becfe0` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/gen_wdp_o01_admission_floor.md` |
| `atlas/ANA-004-WDP/docs/generative_histories_contextual_compression_derivation.md` | `042c66ab1194` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/generative_histories_contextual_compression_derivation.md` |
| `atlas/ANA-004-WDP/docs/genesis_bridge_register.md` | `d11a29f529b9` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/genesis_bridge_register.md` |
| `atlas/ANA-004-WDP/docs/genesis_construction.md` | `4332fec3a13e` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/genesis_construction.md` |
| `atlas/ANA-004-WDP/docs/genesis_ongoing_fixed_carrier_bridge.md` | `5dcd5806c354` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/genesis_ongoing_fixed_carrier_bridge.md` |
| `atlas/ANA-004-WDP/docs/genesis_qm_realification_bridge.md` | `6bde624cc538` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/genesis_qm_realification_bridge.md` |
| `atlas/ANA-004-WDP/docs/genesis_to_wdp_derivation_programme.md` | `8c6f4bd06c1a` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/genesis_to_wdp_derivation_programme.md` |
| `atlas/ANA-004-WDP/docs/guarded_chain_transport_lean_build.txt` | `ea946b696dc6` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/guarded_chain_transport_lean_build.txt` |
| `atlas/ANA-004-WDP/docs/guarded_schedule_topology.md` | `d5ee49db8b5e` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/guarded_schedule_topology.md` |
| `atlas/ANA-004-WDP/docs/guarded_schedule_topology_lean_build.txt` | `084666018834` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/guarded_schedule_topology_lean_build.txt` |
| `atlas/ANA-004-WDP/docs/guarded_schedule_topology_verification.md` | `3782e38705a8` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/guarded_schedule_topology_verification.md` |
| `atlas/ANA-004-WDP/docs/lane_e_character_duality_completion.md` | `1c9e95e127e3` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/lane_e_character_duality_completion.md` |
| `atlas/ANA-004-WDP/docs/legacy_observer_inventory.json` | `2d5a3171a096` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/legacy_observer_inventory.json` |
| `atlas/ANA-004-WDP/docs/marked_result_refinement.md` | `6d955a85c21f` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/marked_result_refinement.md` |
| `atlas/ANA-004-WDP/docs/minimum_cost_sufficient_observation.md` | `12e7761af7e6` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/minimum_cost_sufficient_observation.md` |
| `atlas/ANA-004-WDP/docs/native_future_retention.md` | `9b21bfab29e4` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/native_future_retention.md` |
| `atlas/ANA-004-WDP/docs/native_owner_decomposition.md` | `ad80ef312d99` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/native_owner_decomposition.md` |
| `atlas/ANA-004-WDP/docs/observation_scope_and_literature.md` | `182a3201e46b` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/observation_scope_and_literature.md` |
| `atlas/ANA-004-WDP/docs/observer_adapter_completion.md` | `53f7a4087458` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/observer_adapter_completion.md` |
| `atlas/ANA-004-WDP/docs/paper_contract.md` | `2ab4b9f134da` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/paper_contract.md` |
| `atlas/ANA-004-WDP/docs/plan_odm_toric_boundary.md` | `bc6d8948e294` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/plan_odm_toric_boundary.md` |
| `atlas/ANA-004-WDP/docs/primitive_admission_and_transport.md` | `602a4d87b278` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/primitive_admission_and_transport.md` |
| `atlas/ANA-004-WDP/docs/primitive_execution_refinement.md` | `0d9622ecf72a` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/primitive_execution_refinement.md` |
| `atlas/ANA-004-WDP/docs/programme_completion_audit.md` | `c027001e95c5` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/programme_completion_audit.md` |
| `atlas/ANA-004-WDP/docs/protected_subgroup_character_quotients.md` | `080f44df2719` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/protected_subgroup_character_quotients.md` |
| `atlas/ANA-004-WDP/docs/protected_subgroup_verification.md` | `855707f2c9ee` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/protected_subgroup_verification.md` |
| `atlas/ANA-004-WDP/docs/quadrant_index.md` | `53750068a4bb` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/quadrant_index.md` |
| `atlas/ANA-004-WDP/docs/question_preserving_encoding.md` | `454acda20426` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/question_preserving_encoding.md` |
| `atlas/ANA-004-WDP/docs/realizable_observation.md` | `18e3fecea58e` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/realizable_observation.md` |
| `atlas/ANA-004-WDP/docs/references.md` | `b6215cc88c49` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/references.md` |
| `atlas/ANA-004-WDP/docs/rejection_rule_reuse.md` | `d155280c952d` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/rejection_rule_reuse.md` |
| `atlas/ANA-004-WDP/docs/sharp_certified_progress_theorem.md` | `fe92fd7e5b18` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/sharp_certified_progress_theorem.md` |
| `atlas/ANA-004-WDP/docs/source_execution_refinement.md` | `c684138a1540` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/source_execution_refinement.md` |
| `atlas/ANA-004-WDP/docs/source_observer_world_adapter.md` | `b629e7baf498` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/source_observer_world_adapter.md` |
| `atlas/ANA-004-WDP/docs/source_operator_observer_adapters.md` | `875554a6f872` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/source_operator_observer_adapters.md` |
| `atlas/ANA-004-WDP/docs/source_recovery_report.md` | `86506599f28b` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/source_recovery_report.md` |
| `atlas/ANA-004-WDP/docs/source_replay_and_remaining_derivations.md` | `1e9f5d1c31b1` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/source_replay_and_remaining_derivations.md` |
| `atlas/ANA-004-WDP/docs/sparse_chain_transport_lean_build.txt` | `59f6a05ba3f0` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/sparse_chain_transport_lean_build.txt` |
| `atlas/ANA-004-WDP/docs/sparse_chain_transport_verification.md` | `dbab31371066` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/sparse_chain_transport_verification.md` |
| `atlas/ANA-004-WDP/docs/sparse_guarded_chain_transport.md` | `d122cf67da63` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/sparse_guarded_chain_transport.md` |
| `atlas/ANA-004-WDP/docs/sql_normal_form_presentation.md` | `195dab0a8895` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/sql_normal_form_presentation.md` |
| `atlas/ANA-004-WDP/docs/universal_epistemic_no_go_theorem.md` | `fe45d263175f` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/universal_epistemic_no_go_theorem.md` |
| `atlas/ANA-004-WDP/docs/wd2_descriptions.md` | `a2d11cb18e62` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/wd2_descriptions.md` |
| `atlas/ANA-004-WDP/docs/wd2_finite_distinction_carriers.tex` | `f515068efcbc` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/wd2_finite_distinction_carriers.tex` |
| `atlas/ANA-004-WDP/docs/wd2_keywords.md` | `1a79eb18c59b` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/wd2_keywords.md` |
| `atlas/ANA-004-WDP/docs/wd2_open_targets.md` | `0dbfbde9b36c` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/wd2_open_targets.md` |
| `atlas/ANA-004-WDP/docs/wd2_quick_start.md` | `1d9ed95ff043` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/wd2_quick_start.md` |
| `atlas/ANA-004-WDP/docs/wd2_references.md` | `d750f59243b7` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/wd2_references.md` |
| `atlas/ANA-004-WDP/docs/wdp_historical_source_provenance.json` | `b97b56eeaad4` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/docs/wdp_historical_source_provenance.json` |
| `atlas/ANA-004-WDP/lean4/AmplitudeBridge.lean` | `c49d2cb1f144` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/AmplitudeBridge.lean` |
| `atlas/ANA-004-WDP/lean4/ClassicalCorner.lean` | `1ae3860b1b94` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/ClassicalCorner.lean` |
| `atlas/ANA-004-WDP/lean4/ClassicalPackage.lean` | `e8b7f03029ee` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/ClassicalPackage.lean` |
| `atlas/ANA-004-WDP/lean4/Composition.lean` | `d728eac8afa9` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/Composition.lean` |
| `atlas/ANA-004-WDP/lean4/DyadicCompactOpen.lean` | `379a25395a4a` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/DyadicCompactOpen.lean` |
| `atlas/ANA-004-WDP/lean4/EmpiricalModel.lean` | `4874d990af5c` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/EmpiricalModel.lean` |
| `atlas/ANA-004-WDP/lean4/InstrumentAdapter.lean` | `a639342bfbd1` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/InstrumentAdapter.lean` |
| `atlas/ANA-004-WDP/lean4/PacketAdapter.lean` | `013461a89a90` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/PacketAdapter.lean` |
| `atlas/ANA-004-WDP/lean4/PresentationCompletion.lean` | `7b06d94e5523` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/PresentationCompletion.lean` |
| `atlas/ANA-004-WDP/lean4/PresentationDuality.lean` | `b97df1cd1373` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/PresentationDuality.lean` |
| `atlas/ANA-004-WDP/lean4/ProtectedCharacterQuotient.lean` | `5a16cfa0c75a` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/ProtectedCharacterQuotient.lean` |
| `atlas/ANA-004-WDP/lean4/ToleranceAdapter.lean` | `f577a27ef14a` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/lean4/ToleranceAdapter.lean` |
| `atlas/ANA-004-WDP/paper.md` | `d5725dba54bd` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/paper.md` |
| `atlas/ANA-004-WDP/paper_change_log.md` | `10ff54cc889b` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/paper_change_log.md` |
| `atlas/ANA-004-WDP/paper_claim_ledger.md` | `3f3595110542` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/paper_claim_ledger.md` |
| `atlas/ANA-004-WDP/scripts/capture_axiom_report.py` | `7f34628b6b36` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/capture_axiom_report.py` |
| `atlas/ANA-004-WDP/scripts/check_causal_execution.py` | `28f4a3941939` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/check_causal_execution.py` |
| `atlas/ANA-004-WDP/scripts/check_causal_three_cells.py` | `88a6257c1b95` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/check_causal_three_cells.py` |
| `atlas/ANA-004-WDP/scripts/check_guarded_coherence.py` | `96037b0cb9e8` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/check_guarded_coherence.py` |
| `atlas/ANA-004-WDP/scripts/check_ideal_prices.py` | `c67609410079` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/check_ideal_prices.py` |
| `atlas/ANA-004-WDP/scripts/check_ideal_swaps.py` | `5b0d4c6786f4` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/check_ideal_swaps.py` |
| `atlas/ANA-004-WDP/scripts/check_paper_contract.py` | `5935d3d3181e` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/check_paper_contract.py` |
| `atlas/ANA-004-WDP/scripts/export_reading_sections.py` | `b76d17299d53` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/export_reading_sections.py` |
| `atlas/ANA-004-WDP/scripts/profile_kn_projective_scaling.py` | `e5f1cda2b384` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/profile_kn_projective_scaling.py` |
| `atlas/ANA-004-WDP/scripts/regen_sha256sums.py` | `3d488ae06a23` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/regen_sha256sums.py` |
| `atlas/ANA-004-WDP/scripts/verify_finite_derivations.py` | `3c44bfc8e4d6` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/verify_finite_derivations.py` |
| `atlas/ANA-004-WDP/scripts/verify_guarded_schedule_topology.py` | `d9de68cdbef0` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/verify_guarded_schedule_topology.py` |
| `atlas/ANA-004-WDP/scripts/verify_observer_source_archive.py` | `a5b5f3d3d3d8` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/verify_observer_source_archive.py` |
| `atlas/ANA-004-WDP/scripts/verify_reasoning_refinement.py` | `42d765561dde` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/verify_reasoning_refinement.py` |
| `atlas/ANA-004-WDP/scripts/verify_source_provenance.py` | `05bb09306d86` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/verify_source_provenance.py` |
| `atlas/ANA-004-WDP/scripts/verify_sparse_chain_transport.py` | `c67f7b8b9cd7` | `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/scripts/verify_sparse_chain_transport.py` |
