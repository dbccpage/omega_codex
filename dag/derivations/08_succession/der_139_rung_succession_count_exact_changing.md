---
id: "DER-139"
code: "L57-RUNG-SUCCESSION-COUNT-EXACT-CHANGING"
title: "Changing-Count Succession on RungRegime: Element Difference, Path-Freeness, Order, Non-Definability and Regime No-Return"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.RungSuccessionCount"
lean_file: "fm/lean/WitnessedDifference/RungSuccessionCount.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_rung_succession_count_verification.json"
parents:
  - "DER-106"
  - "DER-73"
  - "DER-134"
  - "OWE-01"
  - "OWE-04"
  - "OWE-03"
children: []
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_rung_succession_count_mutations.rs"
ledger_rows:
  - "N12"
  - "N30"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-139: Changing-Count Succession on RungRegime: Element Difference, Path-Freeness, Order, Non-Definability and Regime No-Return

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction.

Setting: `RungRegime`, `replayRung`, and the count `changes b h` of rounds in which the regime
changes (DER-134). Two other counts of a history come from `WdpBatch11`: `admittingCount h` (every
event that is not a supply) and `everyCount h` (every event).

In plain English: of the three ways to count the rounds of a history, only the changing count is
fixed by the two ends, and it equals the growth in element count.

1. Exact law (cited from DER-134, `RungRoundCounts.elems_eq_base_add_changes`):
   `rungElems r = rungElems b + changes b h`. Here it is restated as a difference:
   `changes b h = rungElems r - rungElems b`.
2. Path-freeness: two histories from `b` to the same `r` have equal `changes`.
3. Order: `changes b h <= admittingCount h <= everyCount h`, both inequalities strict on fixtures.
4. Non-definability: no function of (base, regime reached) gives `everyCount` or `admittingCount`;
   no function of the regime reached alone gives `changes`.
5. No return: after a changing first event, every regime reached later has strictly more elements
   than the base and is not the base.

## §2. Derivation

Difference form. `changes_eq_size_sub` rewrites the cited law in `Nat`;
`changingCount_eq_size_diff` is the `Option` form for `WdpBatch11.changingCount`.
`changes_path_free` follows because the right-hand side depends only on `b` and `r`.
`changes_from_genesis : changes genesisRegime h = rungElems r` (the genesis regime has no
elements).

Order. `changeW_supply` (a supply never changes the regime), `admittingCount_cons`,
`changeW_le_admitting` (a round that changes the regime is an admitting event),
`changes_le_admitting` (induction), `changes_le_admitting_le_every`.

Non-definability. Each is a pair of histories with the same ends and different counts:
`every_not_given_base`, `admitting_not_given_base`. `changing_not_of_regime` uses two bases
reaching one regime with different `changes`. Scope: functions of the stated arguments only.

No return. `no_return`: from `stepRung b e = some b'`, `b' != b` and `replayRung h b' = some r`,
the law gives `rungElems b < rungElems b' <= rungElems r`, so `r != b`. No `Clean` hypothesis is
needed (compare `no_return_class` of DER-134, which is up to isomorphism and on a Clean base).

Fixtures: `law_fixture` (three events, two changes, element count 2, and the element count is not
base plus history length), `order_fixture` (both inequalities strict), `no_return_instance`.
Negative fixture: `stutter_returns` (a supply step returns to `baseR2L`, so `no_return` needs a
changing first event).

## §3. Lean Correspondence

Module `WitnessedDifference.RungSuccessionCount` in `fm/lean/WitnessedDifference/RungSuccessionCount.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_rung_succession_count_verification.json`: 17 theorems, axiom tally Quot.sound, propext: 10; propext: 7. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 17 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`changingCount_eq_size_diff`, `changes_eq_size_sub`, `changes_path_free`, `changes_from_genesis`, `changeW_supply`, `admittingCount_cons`, `changeW_le_admitting`, `changes_le_admitting`, `changes_le_admitting_le_every`, `every_not_given_base`, `admitting_not_given_base`, `changing_not_of_regime`, `no_return`, `law_fixture`, `order_fixture`, `no_return_instance`, `stutter_returns`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_rung_succession_count_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M3_step_history_dynamics`, `S5_additive_cost_target`.

Edges:

- from `DER-106` (derives): Imports RungIso through RungRoundCounts: carrier and replay.
- from `DER-73` (derives): Uses WdpBatch11 counts: changingCount, admittingCount, everyCount, stepRung_change_eq_elems_diff.
- from `DER-134` (derives): imports WitnessedDifference.RungRoundCounts (same wave) and builds on its declarations
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): stepRung and replayRung index regimes by event histories.
- from `OWE-03` (requires_admission): The count of changing rounds is an additive cost of a history.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of 19L57G1@217130a
`research/second_succession/lean/SecondSuccession/Count.lean`, `Readings.lean` and
`research/second_symmetry/lean/SecondSymmetry/Grow.lean`.

Differences recorded in the node: the law is cited, not restated; the `Nat` count `changes` is
tied to the `Option` count `changingCount`; the regime-level `no_return` is derived from the law
with no Clean hypothesis.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: the CHANGING reading of a round; carrier
  `RungRegime`; `DecidableEq RungRegime`; non-definability limited to functions of the stated
  arguments.
- No minimum is claimed.
- This is the node closest to "counting recovered from succession" on this rung, and it does not
  reach it: the count is a `Nat` of the host, the step rule `stepRung` is supplied
  (`M3_step_history_dynamics`), and reading a count of rounds as an additive cost is the
  admission `S5_additive_cost_target`. What is derived is that, given those, the changing count is
  a function of the two ends.
- Subtraction is truncated subtraction on `Nat`; the difference form is used only where
  `rungElems b <= rungElems r` holds by the law.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
