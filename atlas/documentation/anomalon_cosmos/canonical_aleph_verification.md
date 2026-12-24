# Verification record for the ANA-000–003 Aleph reconciliation

**Source commit at the start of the work:** `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`  
**Worktree:** `feat/canonicalize-ana-000-003-aleph`  
**Toolchain file:** `fm/lean/lean-toolchain` = `leanprover/lean4:v4.33.0`  
**Lake:** 5.0.0-src+d8b1897 (Lean 4.33.0)  
**Python:** `C:\Users\a343o\AppData\Local\Python\pythoncore-3.14-64\python.exe` 3.14.2

A grammar PASS below is a conformance count. It is not an Aleph theorem, a decoder, or an evaluation.

## Performed

| Command | cwd | Exit | What was counted |
| --- | --- | --- | --- |
| `lake build Aleph.«0.0.0.0.6.TeachingInterface»` | `fm/lean` | 0 | 7 jobs. No `#print axioms` in that module. |
| `lake build Aleph.«0.9.1.0.0.AnaPaperAdapters»` | `fm/lean` | 0 | 27 jobs, about 12s. Cone through grammar, licensed frames, and the adapter. |
| same target, after adding `#print axioms` for `receive_exact` and `O` | `fm/lean` | 0 | 1.7s replay. No `warning:` lines in the log. |

Printed axiom lines from the second adapter build:

- `Aleph.PointedRelations.receive_exact`: does not depend on any axioms
- `Aleph.Obstruction.O`: does not depend on any axioms
- `Aleph.Obstruction.O_blocks_factors` and the other printed obstruction theorems in that file: do not depend on any axioms
- `Aleph.LicensedFrames.bytes_underdetermine_occurrence`: does not depend on any axioms
- `Aleph.LicensedFrames.licensed_induced_initial`: `[Quot.sound]`
- `Aleph.FiniteLadderReadings.g3_not_transitive`: does not depend on any axioms
- `Anomalon.ANA000.directed_witness_and_constant_report_are_different_contracts`: does not depend on any axioms
- `Anomalon.ANA001.empty_expr_boundary`: does not depend on any axioms
- `Anomalon.ANA001.counting_forces_one_under_capacity`: `[propext]`
- `Aleph.GrammarMinimum.L_item_minimum`, `F_item_minimum`, `L_lex_minimum`, `F_lex_minimum`, `L_tied_minimum`: `[propext, Quot.sound]`
- `Aleph.CyclePeriod.period_comp_d0_zero`, `exact_iff_period_zero`, `nonzero_period_not_exact`: `[propext, Quot.sound]`
- `Anomalon.ANA002.coboundary_period_zero`, `unit_flux_not_exact`: `[propext, Quot.sound]`
- `Anomalon.ANA003.three_point_nearness_fails_to_chain`: does not depend on any axioms

`propext` and `Quot.sound` are the standard Lean axioms named by `#print`. No `sorryAx` and no `Classical.choice` appeared in these lines. That is not a claim that every unprinted declaration is free of them.

| Command | cwd | Exit | Count |
| --- | --- | --- | --- |
| `python check_canonical_aleph_alignment.py --self-test` | repo root | 0 | 56 rows; mutations rejected |
| `python replay_report_need_obstruction.py` | repo root | 0 | 3 checks, including the status-flag refusal |
| `python classify_ana_education.py` and `--check` | repo root | 0 | 880 files classified, none as a canonical adapter |
| `python ANA-000-PREGEN/code/check_pre_genesis.py` | repo root | 0 | 30 cases, 3 starts |
| `python ANA-001-SN/education/code/check_sn.py` | repo root | 0 | 85 cases, 12 starts |
| `python ANA-002-MSSN/education/code/check_mssn.py` | repo root | 0 | 39 cases, 22 starts |

## Not performed

- `lake build Aleph` for the whole aggregate
- Rebuild of `ConstructionReceipts` (indexed collision and carrier inequality were read, not rechecked)
- `#print axioms` inside `TeachingInterface.lean`
- `fm/code/replay_aleph_genesis_minima.py` (the three-and-five class count stays conditional and unchecked here)
- `lake env lean verification/RepairContracts.lean`
- `lake env lean --run verification/ExportPassageCases.lean`
- Cargo tests. `pregenesis_owe05_slice.rs` was not edited. Rust finite offers are not claimed equivalent to Lean types.
- `ANA-003-GEN/code/verify_lean4_atlas.py`, `verify_atlas_bindings.py`, `verify_chunk0_custody.py`
- Unpacking or rebuilding `docs/ANA-001_Sn_Suite.zip`
- Rebuilding `PreGenesisOwe05Bridge.lean`

## Adversarial notes on the thirteen assertions

1. The two `EXACT` rows are `receive_exact` and the abbrev `O`. Both excerpts occur in the cited files. Both were printed with no axioms. No other row is `EXACT`.
2. `Licensed`, `HasCapacity id`, the declared grammar task, and `max_items` / `max_arity` are written in the papers that use them.
3. `g3_not_transitive` is purchased nearness, not a quotient. Equivalence laws stay a separate supply.
4. `empty_source_no_pair` and `empty_source_no_factors` are both stated. Absence of a pair is not a decoder.
5. `equality_postprocess_is_removal` keeps the need. The replay refuses an unchanged report.
6. `repaired_by_status_flag` ignores the flag and recomputes the obstruction. The self-test exits if the flag clears it.
7. The papers separate one pair, a preserved distinction, task adequacy, an executed repair, and a minimum.
8. Grammar minima name the task, the cost, and the attained value. The infinite tie family blocks an unrestricted uniqueness claim.
9. `empty_expr_no_lawful_lift_to_unit` is not a glyph lower bound. The counting theorem is one lift for one `repS`.
10. `D = 0` stays. `MSS-8` and `MSS-18` are `NOT_PORTED`.
11. Chapter 6 stays a historical deferred chapter. No unrestricted physical theorem was added.
12. `MSS-2 = S(2)` and the Postnikov identification stay `REFUTED`.
13. The mark does not generate later carriers. `OWE-05` stays open. Endogenous horizon theorems stay unported.

## CODA candidate rows, 2026-12-15

This section does not replace the 56-row receipt above. The reviewed pin `54c189efa68be4c4c8917a0910c47b0aa08c091c` is not in this clone. The rows were checked against `bc514db18c3e89eb996f310830e5a048451e6eeb`. No Lean build was run for these rows. `axiom_footprint` on the new rows is `not-printed`. None of the new rows is `EXACT`.

`py -3.12 atlas/documentation/anomalon_cosmos/check_canonical_aleph_alignment.py --self-test` exited 1. The file then held 88 data rows, 19 of them `CODA-*`. Phrase checks returned no errors. The 19 CODA rows produced no validation errors. The 15 failures were already present in the HEAD crosswalk:

- `ANA001-TALLY`, `ANA001-HERON`, `ANA001-ZIP`: missing `ANA-001-SN/docs/ANA-001_Sn_Suite.zip`
- `ANA001-BOUNDED`: missing `fm/lean/Aleph/CampaignRecord.md`
- `ANA001-Q01` through `ANA001-Q07`: missing `ANA-001-SN/docs/ANA-001_Sn.md`
- `ANA001-Q09`: disposition `FORMALIZED (DECLARED FINITE CALCULUS)` is not in the checker vocabulary
- `ANA001-Q10`: disposition `DISCHARGED` is not in the checker vocabulary
- `ANA001-PRIMESUM`: missing `ANA-001-SN/docs/signed_sum_audit.md`
- `ANA002-PARSE`: missing `ANA-002-MSSN/education/code/check_mssn.py`

Those fifteen rows were not rewritten. The deposited CODA PDFs, TeX sources, and checksum manifests were not regenerated.
