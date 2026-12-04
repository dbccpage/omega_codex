# WdpBatch9 and WdpBatch12 observable-table corrections (wave 2, slice S25)

Date: 2026-11-10. Scope: two definitions in existing Lean modules, two new consistency theorems, the receipts that bind those sources, and the two DAG nodes that list the modules' theorems. This is an Omega-side correction, not a port: no legacy file was copied.

Source of truth: 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`.

- `research/second_stake/PREDICTIONS.md` lines 17-22 (observables O1..O6) and 33-41 (rules E1..E9 with the observables each reads).
- `research/second_stake/rules.py` lines 114-123 (`MENU`).
- `research/second_engine/lean/SecondEngine/Census.lean` lines 56-65 (`Rule.obs`) and the count theorems `count_six_members`, `literal_count_seven_members`, `literal_count2_seven_members`.

All three agree on this table:

| Rule | Observables read | Omega `StakeObservable` |
|---|---|---|
| E1 | O1 | profileEquality |
| E2 | O2 | profileEmptiness |
| E3 | O4 | pairOrbitMembership |
| E4 | O4 | pairOrbitMembership |
| E5 | O3 | profileSize |
| E6 | O3, O4 | profileSize, pairOrbitMembership |
| E7 | O2 | profileEmptiness |
| E8 | O6 | requirementPattern |
| E9 | O5 | classCount |

## Defect 1: `WdpBatch9.primaryObservable`

File: `fm/lean/WitnessedDifference/WdpBatch9.lean`.

Before: `E7 => classCount`, `E9 => profileEquality`. Both disagree with the source (E7 reads O2, profile emptiness; E9 reads O5, class count). `E2 => profileEmptiness` was already right. PLAN.md section 4 and the S25 line of the wave-2 plan say "misassigns E2, E7 and E9"; the source check finds E7 and E9 only. The E2 mention comes from the unit note that E2 and E7 read the same observable, so one of the two entries had to be wrong; it was E7.

After: `E7 => profileEmptiness`, `E9 => classCount`. The definition was not used by any theorem, which is how the error stayed unnoticed.

Added, so the two tables are checked against each other and against `readsPairOrbit` (the theorem does not check them against the legacy source; that comparison is the table above, done by reading the three files):

- `ruleObservables : StakeMenuRule -> List StakeObservable`, the full source table above (E6 reads two).
- `stake_rule_observables_census` (decided facts about the declared tables): each rule's `primaryObservable` is in its `ruleObservables`; `readsPairOrbit r` holds exactly when pair-orbit membership is in `ruleObservables r`; E6 is the only rule reading two observables; E2 and E7 read the same list, and so do E3 and E4; class count is read by E9 alone and the requirement pattern by E8 alone; each of the six observables is read by some rule.

These are finite facts about a declared menu. They do not derive any invariance, and a table that swapped E1 with E2 and E7 consistently in both definitions would still pass; what the theorem rules out is the two definitions drifting apart, which is the defect found here.

## Defect 2: `WdpBatch12.ruleObsCount`

File: `fm/lean/WitnessedDifference/WdpBatch12.lean`.

Before: a separate table giving E6, E8 and E9 two observables each. The source gives E8 `[o6]` and E9 `[o5]`; only E6 reads two.

After: `ruleObsCount r := (ruleObservables r).length`, so the count has one source and cannot drift from the WdpBatch9 table again.

Effect on existing theorems: none of their statements changed and all still hold. `engineCapCount1_bounds` (6 <= count <= 10, and >= 7 off HALT) and `c1_engine_class_144_and_no_initial` compile unchanged; the extreme members they name (E1 and E4 engines) were not affected by the E8/E9 entries.

Added: `engine_census_tie_counts`, the three tie counts the source records and the old table got wrong.

| Count | Source | Old Omega table | Corrected |
|---|---|---|---|
| members of the 144 with capability count 6 (reading 1) | 16 | 12 | 16 |
| seed-literal members with count 7 (reading 1) | 32 | 24 | 32 |
| seed-literal members with count 7 (growth counted twice) | 16 | 12 | 16 |

The old values follow from six one-observable rules instead of eight: 6 x 2 measures = 12, 6 x 2 x 2 continuations = 24, 6 x 2 = 12.

## Not changed

- `readsPairOrbit`, `checkedInvariantOnRectangle` and the theorem `rung2b_stake_menu_no_member_both_invariant_and_two_kinded`: E3, E4 and E6 stay marked as not checked on the transport rectangle. The legacy `second_engine` tree carries E3/E4 invariance for its own Lean mirror; reconstructing that on Omega's `RungRegime` needs the regime isomorphism (wave 2 slice S24) and is a wave-3 slice. Until then Omega's cell is unchanged. E6 stays OPEN in every case.
- The docstring of `c1_engine_class_144_and_no_initial` still cites `minima_differ_at_genL` while the Lean compares `allApartStake` with `freeStake` at `baseR2L`, and `engine_not_subset_opposite_measure` is narrower than the source's `no_initial`. Both are recorded in `units/L57-research-19.map.json`; neither is part of this slice.
- No Python file referenced either definition (grep for `primaryObservable`, `primary_observable`, `ruleObsCount`, `rule_obs_count` outside `atlas/` finds only the two Lean files and the integration records).

## Receipts and DAG

Regenerated with `python3 scripts/check_primitive_difference.py --module <M> --receipt <path>` and then checked with `--verify-receipt`:

- `docs/wdp_batch9_verification.json` (source changed; 18 -> 19 theorems).
- `docs/wdp_batch12_verification.json` (source changed; 18 -> 19 theorems).
- `docs/wdp_batch10_verification.json` and `docs/wdp_batch13_verification.json` (no source change; their `direct_imports` hash of WdpBatch9 / WdpBatch12 changed).

DAG: `stake_rule_observables_census` is appended to the `lean_theorems` of DER-50 and `engine_census_tie_counts` to those of DER-74, and DER-74's statement now says 19 theorems and names the tie counts. The validator requires every receipt theorem to be listed by some node.

Mutation test: `tests/test_wdp_batch9_12_observables_mutations.py` puts each old entry back, or changes one corrected count, and requires the build to fail (9 mutants; all fail because `decide` refutes the mutated statement).
