---
id: "DER-168"
code: "FINITE-COMPUTATION-ORBIT-PERIODICITY-CENSUS"
title: "Bounded census: orbit preperiod and period on a 3-datum setting (192 runs) and all maps on n <= 5 points"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.PrefixThreads"
lean_file: "fm/lean/Math/WitnessedDifference/PrefixThreads.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_prefix_threads_verification.json"
parents:
  - "DER-126"
  - "OWE-01"
  - "OWE-03"
children: []
rust_checks:
  - "code/rust/checks/checks_g07/src/bin/check_orbit_periodicity_census.rs"
  - "code/rust/checks/checks_g07/tests/test_check_orbit_periodicity_census.rs"
ledger_rows:
  - "N23"
  - "N25"
  - "N26"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-168: Bounded census: orbit preperiod and period on a 3-datum setting (192 runs) and all maps on n <= 5 points

## §1. Statement

**Claim label: COMPUTED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

This node is a FINITE_COMPUTATION node. Its counts are produced by the Python check named below, not by Lean. The Lean theorems bound to it are general statements of the parent module that the counts instantiate at a stated bound. This paper did not run the Python check; the numbers below are the ones recorded in the DAG node.

Object: orbits of a self-map of a finite carrier, `orbit g x 0 = x`, `orbit g x (t+1) = g (orbit g x t)`.
The preperiod `i` and period `k > 0` of an orbit satisfy `orbit (i + k + t) = orbit (i + t)`.

In plain English: enumerate small cases and check that the first repetition of an orbit on `n`
points always comes with `i + k <= n`, and that `n` cannot be lowered.

Recorded counts:

- (A) A recorded 3-datum, 3-operation setting: 64 deterministic programs from each of 3 starts,
  192 runs at fuel 12 (a datum with no enabled operation halts the run). Largest preperiod 2,
  largest period 3, largest preperiod + period 3, every sum at most 3. The tape-repeat check
  compares at least one tape index on 104 of the 192 runs, 0 failures, and is empty on the 88
  runs that halt early.
- (B) Every total function on `n` points for `n = 1..5` from every start (1, 8, 81, 1024, 15625
  runs). Largest preperiod + period is `n` for each `n` (attained by the `n`-cycle and by the
  chain; largest preperiod 4 and largest period 5 at `n = 5`).
- Preperiod and period were computed two ways (a visited map and a scan over `(i, k)`), 0
  disagreements.

Cost measure of the enumeration: runs examined, 16931 in all. Not a bound on work.

Bound refuted. Task: find a repetition in the orbit of `x` under `g`. Comparison class: every `g`
on `[0, n)` and every `x < n`, all admissible index pairs `(i, k)`. Cost measure: `i + k`. The
claim `i + k <= n - 1` fails for the `n`-cycle from 0, `n = 1..5`: every admissible pair with
`i, k <= 2n` (repeat checked on a window of `3n` steps) has `i + k >= n`, and the least is `(0, n)`.

## §2. Derivation

What the counts instantiate (Lean theorems of DER-126's module, general statements):

- "every sum is at most `n`": `orbit_eventually_periodic` gives, for every `g` mapping `[0, n)`
  into itself and `x < n`, some `i`, `k` with `0 < k`, `i + k <= n` and the repetition for all `t`.
- "`n - 1` fails on the cycle": `cycle_period_sum_ge` states that every repetition on the
  `n`-cycle from 0 has `n <= i + k`. The Lean statement is for all `i`, `k`; the census checks it
  on a window.
- "`n` is attained": `cycle_period_sum_eq` (for `0 < n`).
- The 4-cycle orbit values on 8 steps: `cycle_fixture_four`.

Direction of support. The theorems cover all `n`; the census agrees at `n <= 5` and on the
recorded 192-run setting, and adds the distribution facts (largest preperiod, largest period, how
many runs halt early) that no theorem states.

Negative cases recorded in the node: halving the period on named runs is refused by the tape
check; the `n - 1` claim is refused.

## §3. Lean Correspondence

Module `WitnessedDifference.PrefixThreads` in `fm/lean/Math/WitnessedDifference/PrefixThreads.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_prefix_threads_verification.json`: 43 theorems, axiom tally Quot.sound, propext: 32; none: 10; propext: 1. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

This node binds 4 of the 43 theorems of that receipt (the module belongs to another node; see the edges). Every name below was checked against a `theorem` declaration in the source file:

`orbit_eventually_periodic`, `cycle_period_sum_ge`, `cycle_period_sum_eq`, `cycle_fixture_four`.

Python checks named by the node (not run by this paper): `scripts/check_orbit_periodicity_census.py`, `tests/test_check_orbit_periodicity_census.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `S5_additive_cost_target`.

Edges:

- from `DER-126` (derives): The finite computation instantiates 4 statements of this module at a stated bound and extends none of them beyond it.
- from `OWE-01` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.
- from `OWE-03` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name S5_additive_cost_target.

## §5. Source Provenance and Differences

Recorded in the node: 19L57G1@217130a `research/coherent_process_limits/limits.py`, `CLAIMS.md`
and `evidence/limits.json`, and `research/represented_execution/control.py` and
`evidence/process.json`. The script is `scripts/check_orbit_periodicity_census.py` with its test
`tests/test_check_orbit_periodicity_census.py`; per the script header the operation tables of
census A are embedded in the script as data.

## §6. Limits and What Is Not Claimed

- A pass does not show anything for larger carriers, other operation tables or other fuels (node).
- On the 88 runs that halt early the tape-repeat check is empty: it compares nothing, so it
  supports nothing for those runs.
- The census check of `cycle_period_sum_ge` is on a window (`i, k <= 2n`, `3n` steps); the
  unbounded statement is the Lean theorem, not the census.
- 16931 is a count of runs, a cost of the enumeration, not a minimum.
- In census A a halted run is treated as staying at its datum. That is a convention of the
  script; the Lean `orbit` is for total `g`.

## §7. Discrepancies

None between the node's Lean bindings and the source: the four bound names exist in
`fm/lean/Math/WitnessedDifference/PrefixThreads.lean` with the statements used above.

The same bookkeeping observation as for the other census nodes: bucket DERIVED, receipt shared
with DER-126 (43 theorems, of which this node binds 4), and the numbers in the statement are
Python output that no Lean declaration states.
