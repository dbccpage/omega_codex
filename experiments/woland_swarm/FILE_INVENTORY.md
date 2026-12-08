# FILE_INVENTORY

**AuthorityEffect:** None.
**authorized_by:** None.

## Terms

This ledger `holds_on` `experiments/anomalon/MASTER_FILE_LIST.tsv`. That file's header is `scope_group`, `top_subfolder`, `repo_rel_path`, `extension`, `bytes`, `file_kind`, `sha256`. This ledger `supplies_terms` one output row for each data row: `scope_group`, `repo_rel_path`, `sha256`, `bytes`, `file_kind`, `subsystem_pillar`, `disposition`, `target_path_in_woland_swarm`, `losing_id`. The `Receipt` is the count block below. `AuthorityEffect` stays `None`.

`sha256` and `bytes` are copied from the master list. This pass did not recompute them from disk. One source row, `experiments/anomalon/MASTER_FILE_LIST.tsv`, stores the sentinel `SELF_FILE` in both `bytes` and `sha256`. That sentinel is copied unchanged. The other 2621 rows carry a 64-character lowercase hex `sha256` and a decimal `bytes` value.

## Counts

| check | value |
| --- | ---: |
| row_count | 2622 |
| duplicate_paths | 0 |
| unmapped | 0 |
| build_artifact_count | 86 |
| build_artifacts_excluded_ok | true |
| swarm3_rows | 37 |
| swarm3_readonly_ok | true |
| genesis_rows | 35 |
| genesis_readonly_ok | true |
| prompt_referenced_readonly_rows | 178 |
| prompt_ref_readonly_ok | true |
| winning_exact_paths_missing | 0 |
| losing_exact_paths_missing | 0 |

### Disposition

| key | count |
| --- | ---: |
| EXCLUDED_BUILD_OR_CACHE | 86 |
| LOSING_RETIRE | 5 |
| READONLY_EXTERNAL_REF | 250 |
| SUPERSEDED_MERGE | 2221 |
| WINNING_ABSORB | 60 |

### subsystem_pillar

| key | count |
| --- | ---: |
| arch_review | 758 |
| cog_ops | 37 |
| eis | 76 |
| genesis_ctrl | 35 |
| gov_ops | 51 |
| lggr_coda | 30 |
| moscow | 12 |
| myasi | 41 |
| oeos | 34 |
| operads | 88 |
| pciv | 80 |
| pfp | 1078 |
| qm_reasoner | 17 |
| readonly_ref | 178 |
| swarm | 10 |
| v0 | 15 |
| woland | 82 |

## Path rule

Disposition is assigned in this order. The first match wins.

1. `file_kind` `build_artifact` is `EXCLUDED_BUILD_OR_CACHE`. Pillar follows the path. These 86 rows sit under `experiments/anomalon/architecture_review/swarm3/` and use pillar `arch_review`.
2. A path under `code/rust/anomalon/swarm3_pilots/` is `READONLY_EXTERNAL_REF` with pillar `arch_review`.
3. A path under `experiments/0_u0_u1_genesis_results/` is `READONLY_EXTERNAL_REF` with pillar `genesis_ctrl`.
4. `scope_group` `prompt_referenced_readonly` is `READONLY_EXTERNAL_REF` with pillar `readonly_ref`.
5. Five opened files are `LOSING_RETIRE` with `losing_id` `LOSS-PENDING` and landing path `experiments/woland_swarm/LOSING_IDEAS.md`:
   - `experiments/anomalon/omega_engine_v0/_textbooks/textbook_sbe_density_matrix.md`
   - `experiments/anomalon/omega_engine_v0/_textbooks/textbook_sbe_density_matrix_demo_worked_example.py`
   - `experiments/anomalon/omega_engine_v0/_textbooks/textbook_everettian_branching.md`
   - `experiments/anomalon/omega_engine_v0/unified_trace_system.md`
   - `experiments/qm_reasoner/docs/quantum_reasoning_mathlib_sketch.lean`
   The four `omega_engine_v0` files are the Layer B carriers named for retirement in the consolidation terms: the SBE density-matrix textbook, its worked-example script, the Everettian branching note, and the unified trace note whose schema records a `CRYSTALLIZED` promotion. The Lean file's own header calls it an archived uncompiled Mathlib sketch. `000_grounding_analysis.md` is not in this set. It is the Layer A / Layer B cut record and is `WINNING_ABSORB`.
6. `WINNING_ABSORB` is the authority set the later seats are told to absorb, not the whole consolidatable tree:
   - Moscow root control files `README.md`, `MOSCOW_SYSTEM_MAP.md`, `PHASE2_RESEARCH_DESIGN.md`, `wave0_spine_lock.json`, `EXTERNAL_OPPOSITION_REVIEW.md`, `WOLAND_CRATE_BOUNDARY_REVIEW.md`, `WOLAND_RETINUE_V01_OUTLINE.md`, `DESIGN_FILE_MAP.yaml`, and `MASTER_FILE_LIST.tsv`, plus `experiments/anomalon/tests/test_wave0_spine_and_transport.py` and `experiments/anomalon/tests/test_wave2_c1_gluing_and_negative_controls.py`. `GROK_WOLAND_SWARM_CONSOLIDATION_PROMPT.md` is not in this set.
   - `DESIGN.md` and `contracts.py` under `experiments/anomalon/cog_ops/`, `eis/`, `operads/`, `operating_system/`, `pciv/`, and `pfp/`. The sibling `DECOMPOSITION_MANIFEST.yaml` files and `test_wave1_*.py` files stay out of this set because the consolidation terms record those manifests as stale after the path move and record Wave 1 path drift.
   - Every file under `experiments/anomalon/woland/` except `DECOMPOSITION_MANIFEST.yaml` and `tests/test_wave1_woland.py`.
   - Every file under `experiments/anomalon/swarm/`.
   - `experiments/anomalon/architecture_review/non_woland_swarm_design.md`.
   - `experiments/anomalon/omega_engine_v0/_textbooks/000_grounding_analysis.md`.
7. Every remaining row is `SUPERSEDED_MERGE`. That includes `experiments/anomalon/000_oepfp/` through `experiments/anomalon/009_oeops/`, the rest of `architecture_review/`, `experiments/myasi/`, the rest of `experiments/qm_reasoner/`, the rest of `omega_engine_v0/`, the stale manifests, the Wave 1 tests, and the Grok consolidation prompt. `SUPERSEDED_MERGE` means the row is scheduled to fold into a landing file. It does not mean the row was refuted.

`losing_id` is blank except on `LOSING_RETIRE`, where it is `LOSS-PENDING`. `target_path_in_woland_swarm` is blank on `READONLY_EXTERNAL_REF` and `EXCLUDED_BUILD_OR_CACHE`.

Pillars for the consolidatable tree follow the top folder: `000_oepfp` and `pfp` are `pfp`; `001_oelggr` is `lggr_coda`; `002_oeop` and `operads` are `operads`; `003_oeeis` and `eis` are `eis`; `004_oepciv` and `pciv` are `pciv`; `005_oewoland` and `woland` are `woland`; `006_oecogops` and `cog_ops` are `cog_ops`; `007_oegov` and `009_oeops` are `gov_ops`; `008_oeos` and `operating_system` are `oeos`; `architecture_review` is `arch_review`; `omega_engine_v0` is `v0`; `swarm` is `swarm`; root `experiments/anomalon/` files and `experiments/anomalon/tests/` are `moscow`; `experiments/qm_reasoner/` is `qm_reasoner`; `experiments/myasi/` is `myasi`.

## Landing paths

Landing paths other than this ledger are `PROPOSED_NEW_ARTIFACT` names taken from the consolidation target layout. This pass creates only `experiments/woland_swarm/FILE_INVENTORY.tsv` and `experiments/woland_swarm/FILE_INVENTORY.md`.

| pillar and kind | landing |
| --- | --- |
| `LOSING_RETIRE` | `experiments/woland_swarm/LOSING_IDEAS.md` |
| `moscow` manifest (`MASTER_FILE_LIST.tsv`) | `experiments/woland_swarm/FILE_INVENTORY.tsv` |
| `moscow` python | `experiments/woland_swarm/code/tests/test_woland_swarm.py` |
| `moscow` data | `experiments/woland_swarm/DECISION_CLOSURE_REGISTER.md` |
| other `moscow` docs | `experiments/woland_swarm/README.md` |
| `arch_review` | `experiments/woland_swarm/DECISION_CLOSURE_REGISTER.md` |
| `v0` | `experiments/woland_swarm/paper.md` |
| `swarm` or `lggr_coda` lean4 | `experiments/woland_swarm/lean4/WolandSwarmCore.lean` |
| `swarm` python | `experiments/woland_swarm/code/woland_swarm/fold.py` |
| `myasi` lean4, and non-retired `qm_reasoner` lean4 | `experiments/woland_swarm/lean4/WolandSwarmMachine.lean` |
| `myasi` python | `experiments/woland_swarm/code/woland_swarm/machine.py` |
| `pfp` python | `experiments/woland_swarm/code/woland_swarm/seats.py` |
| `operads`, `eis`, `pciv` python | `experiments/woland_swarm/code/woland_swarm/operad_eis_pciv.py` |
| `woland` or `oeos` python | `experiments/woland_swarm/code/woland_swarm/woland_port.py` |
| `cog_ops`, `gov_ops`, `lggr_coda`, or `qm_reasoner` python | `experiments/woland_swarm/code/woland_swarm/checkers.py` |
| `pfp`, `operads`, `eis`, `pciv` lean4 | `experiments/woland_swarm/lean4/WolandSwarmCore.lean` |
| remaining docs, data, rust, and other non-readonly rows | `experiments/woland_swarm/paper.md` when the pillar rule above does not name a closer landing |

## Claim boundary

1. **What the table supports.** On these Terms, `experiments/woland_swarm/FILE_INVENTORY.tsv` has one row for every data row of `experiments/anomalon/MASTER_FILE_LIST.tsv`, with copied `scope_group`, `repo_rel_path`, `sha256`, `bytes`, and `file_kind`, plus one `subsystem_pillar` and one disposition from the path rule above. The row count is 2622. Duplicate `repo_rel_path` values: 0. Rows without a pillar or disposition: 0. Build artifacts tagged `EXCLUDED_BUILD_OR_CACHE`: 86. Swarm3 pilot paths tagged `READONLY_EXTERNAL_REF`: 37. Genesis paths tagged `READONLY_EXTERNAL_REF`: 35. `prompt_referenced_readonly` rows tagged `READONLY_EXTERNAL_REF`: 178.

2. **What it does not support.** It does not support a disk re-hash of those paths. The master-list row keeps the source sentinel `SELF_FILE` in `bytes` and `sha256`. It does not support that a `WINNING_ABSORB` file has been copied into a new module, that a `SUPERSEDED_MERGE` file has been folded, or that a `LOSING_RETIRE` file has a sealed loss witness beyond `LOSS-PENDING`. It does not support deletion of `experiments/anomalon/`, `experiments/qm_reasoner/`, or `experiments/myasi/`. It does not support writes under `code/rust/`, `experiments/pfp/`, `experiments/0_u0_u1_genesis_results/`, `experiments/ana_000_to_cog_war_asi/`, `.agents/`, or the root `AGENTS.md`. It does not support treating `myasi` or the finite `qm_reasoner` sources as refuted: those rows are `SUPERSEDED_MERGE` into the proposed machine, fold, and checker landings. `AuthorityEffect` is `None`. `authorized_by` is `None`.

3. **Narrowest claim.** On the inspection Terms of this master list, the two files are a complete disposition table for every listed data row, the four mandatory tag checks are the booleans in the count block, and no `repo_rel_path` is repeated.

4. **Next check.** Recompute `sha256` and byte length for every `repo_rel_path` against the checkout. Then replace each `LOSS-PENDING` id with a file-level loss record after the prosecutor pass. Do not delete source trees from this ledger alone.
