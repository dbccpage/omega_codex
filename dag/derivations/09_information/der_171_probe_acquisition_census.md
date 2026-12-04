---
id: "DER-171"
code: "FINITE-COMPUTATION-PROBE-ACQUISITION-CENSUS"
title: "Bounded census (n <= 6): exact equality-probe game values for all, exactly-N and at-most-N class families"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ProbeAcquisition"
lean_file: "fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_probe_acquisition_verification.json"
parents:
  - "DER-122"
  - "OWE-01"
  - "OWE-03"
children:
rust_checks:
  - "code/rust/checks/checks_g07/src/bin/check_probe_acquisition_census.rs"
  - "code/rust/checks/checks_g07/tests/test_check_probe_acquisition_census.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-171: Bounded census (n <= 6): exact equality-probe game values for all, exactly-N and at-most-N class families

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: finite computation (label `FINITE_COMPUTATION` in the script output). It is evidence at the tested sizes only. It instantiates three Lean statements of DER-122 and extends none of them.

**Classification of the results.** The reported values and tables below are finite computation at `n ≤ 6` (path (ii) at `n ≤ 5`). They are not conclusions of the three shared DER-122 theorems `uncovered_pair`, `lower_bound` and `empty_transcript_fixes_nothing`, which state general facts about transcripts and do not state any table value.

**What is computed.** An actor on `n` points is known only through equality probes; its capability is the partition of `{0, …, n − 1}` it induces. A strategy is adaptive. A transcript acquires the actor within a family of partitions when at most one partition of the family is consistent with the answers.

**The minimum computed.** Task: determine the partition. Comparison class: all adaptive pair-equality probe strategies. Cost measure: the number of probes in the worst case over the partitions of the family (the game value). The value is computed by exhaustive minimax for `n ≤ 6`.

**Reported values (finite observations).**

1. Family of all partitions: 0, 1, 3, 6, 10, 15 for `n = 1 … 6`, equal to `n(n − 1)/2` at every `n ≤ 6`.
2. Family "exactly `N` classes": value 0 on the diagonal `n = N` for `N = 2 … 6` (the family has one partition), which differs from the promised count `N(N − 1)/2`. For `N < n ≤ 6` the value equals `N(N − 1)/2 + (n − N)(N − 1)`.
3. Family "at most `N` classes": the value equals `N(N − 1)/2 + (n − N)(N − 1)` in all 21 cells with `1 ≤ N ≤ n ≤ 6`. This is an observation at this bound; no closed form is asserted.
4. Negative cases refused by the script: a complete table one probe short leaves two partitions; every fixed probe order of fewer than 3 probes at `n = 3` leaves a pair that the merge partition separates; the two-member family needs one probe.

Script cost, as reported: 320200 consistent-family states visited by the bitmask minimax, plus 95571 states of a second transcript recursion for `n ≤ 5` (35 families compared, 0 disagreements). These are counts of states examined, not bounds on work.

## §2. The Computation and the Lean Statements It Instantiates

**The script.** `scripts/check_probe_acquisition_census.py` computes each value by two code paths: (i) a memoised minimax over bitmask sets of still-consistent partitions, for `n ≤ 6`; (ii) a recursion over explicit transcripts that recomputes the consistent members from the partitions themselves, for `n ≤ 5`. The script reports every disagreement between the two. The independence is of the search only: both paths share the partition generator, so an error there would affect both.

**Run for this paper.** The script was run once from the clone with the repository's Python environment (standard library only). It ended with `PASS`, `"ok": true`, `"mismatches": []`, `"cost": 320200`, `"cost_path2": 95571`, `"path2_checked": 35`, `"path2_disagreements": []`, `"negative_refused": 13` of 13, the unpromised table `{1: 0, 2: 1, 3: 3, 4: 6, 5: 10, 6: 15}`, and the list of exactly-`N` cells that differ from the promised count equal to the diagonal `(2,2), (3,3), (4,4), (5,5), (6,6)`. The test file `tests/test_check_probe_acquisition_census.py` was not run for this paper.

**Which Lean statements are instantiated.** The DAG records that the counts instantiate the three statements below. The matching of each statement to particular census cases is this paper's reading of that record.

- `uncovered_pair`: a transcript shorter than the number of pairs leaves some pair `x < y < n` unasked. The census case "a complete table one probe short leaves two partitions" is an instance.
- `lower_bound`: under that shortness hypothesis the merge actor `mergeAct x y` has the same transcript as the identity. The census cases on fixed probe orders at `n = 3` are instances, and the unpromised values `n(n − 1)/2` at `n ≤ 6` agree with the bound.
- `empty_transcript_fixes_nothing`: `¬ Fixes 2 []`. The census value 1 for the two-member family on two points is the matching observation.

The other theorems of the module, about `Sharp` evaluators or `information`, are related and are not instantiated by this computation.

**Object difference.** Here acquisition is a partition-fixing criterion: the actor is its partition and the transcript leaves at most one consistent partition. The Lean module states `Sharp` evaluators computed by a rule from a transcript, and records the passage from fixing to a transcript-computed evaluator as open (OWE-18). The two notions are not identified by any theorem.

## §3. Lean Correspondence

Module `WitnessedDifference.ProbeAcquisition` in `fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_probe_acquisition_verification.json`: the receipt records 32 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 18; none: 4; propext: 10. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

This node is a finite computation. It cites 3 of the 32 theorems of that receipt, which are also bound to DER-122 (the node that owns the module). The computation instantiates them at the stated bound and extends none of them.

Lean statements cited (names checked against the Lean source):

- `uncovered_pair`
- `lower_bound`
- `empty_transcript_fixes_nothing`

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03).

Edges:

- from `DER-122` (derives): The finite computation instantiates 3 statements of this module at a stated bound and extends none of them beyond it.
- from `OWE-01` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.
- from `OWE-03` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name S5_additive_cost_target.

## §5. Source Provenance and Differences from the Source

Recorded in the script header: 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, `research/actor_institution/model.py`, `verify.py`, `CLAIMS.md`, `RECEIPT.md`, `input.json` and `tests/test_model.py`. The DAG statement for this node does not itself name the source; the integration record is `dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`.

Historical provenance of the census script: `scripts/check_probe_acquisition_census.py`, which is no longer in the working tree (the repository is Rust and Lean only), read for this paper at omega_codex commit `c4247148381623c7006717dd558b4b81ae74f9e1` with `git show c4247148381623c7006717dd558b4b81ae74f9e1:scripts/check_probe_acquisition_census.py`. Its docstring records the source as 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, paths `research/actor_institution/{model.py,verify.py,CLAIMS.md,RECEIPT.md,input.json,tests/test_model.py}`, and states that the code is written anew from what those files compute. The run reported in §2 is of that script.

The Lean module decides the exactly-`N` refutation at `n = N = 2` only (`promised_count_refuted` in DER-122). The other diagonal cells are finite observations of this script.

## §6. Limits and What Is Not Claimed

- A pass does not show any value for `n ≥ 7`.
- No closed form is asserted for the at-most-`N` or exactly-`N` families; the general statement is owed (OWE-19).
- No statement for every `n` follows from the computation. The statement for every `n` in the unpromised case is the Lean theorem `acquisition_cost_exact` of DER-122, not this node.
- The computed value is a worst-case probe count under the fixing criterion. It is not an entropy, an average cost or a rate.

## §7. Discrepancies between the DAG Text and the Lean

One classification point. The node's `status_detail` is `LEAN4_AND_PYTHON_VERIFIED` and its `lean_theorems` list has three names, all of which are also bound to DER-122. The node's own content is a Python computation (the statement begins `FINITE_COMPUTATION`); no Lean statement carries the reported tables, and the three shared DER-122 theorem links are not their source. The three names are declared in the Lean file with the statements quoted in §2. The DAG statement gives no source revision in its text, while the script header does (§5: 19L57G1 revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`). No disagreement was found between the DAG numbers and the script output of the run above.
