---
id: "DER-111"
code: "L57-PHASE-MULTIPLICITY-REVERSAL-ORBIT-COUNT"
title: "Reversal-Invariant Readouts Separate At Most N/2+1 Values: An Involution Orbit Count"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.PhaseMultiplicity"
lean_file: "fm/lean/Math/WitnessedDifference/PhaseMultiplicity.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_phase_multiplicity_verification.json"
parents:
  - "OWE-01"
  - "DER-62"
children:
  - "DER-173"
  - "DER-195"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g02/tests/test_phase_multiplicity_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-111: Reversal-Invariant Readouts Separate At Most N/2+1 Values: An Involution Orbit Count

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction. This is a finite counting statement about integer-valued functions on an index set with a reversal. It is a standalone node: the bound is a count of orbits of an involution and nothing more. It is not a physical statement, not a statement about amplitudes, and not progress on any amplitude or quantum bridge.

**The model.** Indices are `Nat`s below an order `N`. Reversal is `neg N j = (N − j) % N`. No group structure is used, only this involution. A readout `r : Nat → Int` is invariant (`Invariant N r`) when `r (neg N j) = r j` on the indices below `N`. A list `ps` of indices below `N` is separated by `r` (`Separates N r ps`) when the readout values are pairwise different. `Realizable N k`: some invariant readout separates some list of `k` indices below `N`. `rep N j` is the orbit representative.

**What is derived.**

1. Reversal is an involution on the indices below `N`. For `N ≥ 1` the representative takes exactly the values `0, …, N/2`, each attained, and its fibres are exactly the reversal orbits. So there are `N/2 + 1` orbits (integer division).
2. An invariant readout factors through the representative.
3. **Upper bound.** Task: give `k` chosen indices pairwise different readout values. Comparison class: integer readouts invariant under reversal on the indices below `N`, with all lists of indices below `N`. Cost measure: the order `N` (equivalently, the number `k` of separated values). Bound: `k ≤ N/2 + 1`.
4. **Exact condition.** For `N ≥ 1`, `Realizable N k` holds iff `2k − 2 ≤ N` (truncated subtraction). So for `k ≥ 2` the least order that separates `k` values is `2k − 2`, over the same class and with the same cost measure. The readout `rep` attains it.
5. Instances: order 2 carries exactly 2 values; three values need order at least 4, for every `N` including 0; every `k` is realized at some positive order; order 4 separates 3 and not 4.
6. Gaussian-integer witnesses at order 4, and two decided negative fixtures.

## §2. Derivation

Step 1 (orbits). `neg_neg`: `j < N → neg N (neg N j) = j`. `rep_eq_iff`: for `j, j' < N`, `rep N j = rep N j' ↔ j' = j ∨ j' = neg N j`. `orbit_count` (`0 < N`) states in one place: `rep N j ≤ N / 2` for `j < N`; every `m ≤ N / 2` is `rep N j` for some `j < N`; and the fibre statement of `rep_eq_iff`.

Step 2 (factoring). `readout_factors`: for an invariant `r` and `j < N`, `r (rep N j) = r j`.

Step 3 (the bound). `multiplicity_bound`: `Invariant N r → Separates N r ps → ps.length ≤ N / 2 + 1`. Distinct readout values need distinct orbits; a pigeonhole on `N/2 + 1` slots (`distinct_below_card`) bounds the count.

Step 4 (the exact condition). `realizable_iff` (`0 < N`): `Realizable N k ↔ 2 * k - 2 ≤ N`. Attainment is by the representative readout (`rep_separates`).

Step 5 (instances). `signs_iff`: `Realizable 2 k ↔ k ≤ 2`. `three_needs_four`: `Realizable N 3 ↔ 4 ≤ N`, with no hypothesis on `N`. `finite_order_suffices`: `∃ N, 0 < N ∧ Realizable N k`. The statement is the existence of an order. The explicit witness `N = 2k + 1` is supplied by the construction (the proof term `⟨2 * k + 1, _, (realizable_iff _).mpr _⟩`, which uses `realizable_iff` since `2k − 2 ≤ 2k + 1`) and is named in the module header; it is not part of the conclusion. `order_four_boundary`: `Realizable 4 3 ∧ ¬ Realizable 4 4`.

Step 6 (Gaussian-integer witnesses). These use the carrier and norm of DER-62 (`GaussianIntQuantumReadout`). `sign_pair`: the pairs `(1, 1)` and `(1, −1)` have equal `weights` and `mix` values 4 and 0. `mu4_triple`: the pairs `(1, 1)`, `(1, i)`, `(1, −1)` have equal weights and `mix` values 4, 2, 0. `mu4_readout_invariant`: `Invariant 4 mu4Readout`. `mu4_readout_values`: `(List.range 3).map mu4Readout = [4, 2, 0]`. `mu4_realizes_three`: `Realizable 4 3`.

Step 7 (negative fixtures). `invariance_needed`: the identity readout is not invariant at `N = 4` and separates `[0, 1, 2, 3]`, four indices where the bound is 3. `index_bound_needed`: at `N = 2` the identity readout is invariant and has distinct values on `[0, 1, 2]`, but 2 is not below 2; three indices where the bound is 2.

## §3. Lean Correspondence

Module `WitnessedDifference.PhaseMultiplicity` in `fm/lean/Math/WitnessedDifference/PhaseMultiplicity.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_phase_multiplicity_verification.json`: the receipt records 28 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 19; none: 9. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 28 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `neg_neg`
- `rep_eq_iff`
- `orbit_count`
- `readout_factors`
- `multiplicity_bound`
- `realizable_iff`
- `signs_iff`
- `three_needs_four`
- `finite_order_suffices`
- `order_four_boundary`
- `sign_pair`
- `mu4_triple`
- `mu4_readout_invariant`
- `mu4_readout_values`
- `mu4_realizes_three`
- `invariance_needed`
- `index_bound_needed`

Supporting statements bound to the node: `neg_lt`, `neg_cases`, `rep_le`, `rep_eq_self`, `rep_cases`, `rep_invariant`, `distinct_below_card`, `mem_idx`, `length_idx`, `idx_pairwise`, `rep_separates`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core host logic (S0_lean_core_host).
- from `DER-62` (derives): The order-4 witnesses reuse the Gaussian-integer carrier and norm of GaussianIntQuantumReadout (imported, used in sign_pair, mu4_triple, mu4_readout_invariant, mu4_readout_values, mu4_realizes_three).
- to `DER-173` (derives; DERIVED): imports PhaseMultiplicity and uses weights, mix and sign_pair; quad is mix after a quarter turn of the second amplitude
- to `DER-195` (derives; DERIVED): uses weights and mix of PhaseMultiplicity in the exact decoder and the coherence identity

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core reconstruction of 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, `research/qm_bridge/lean/ResearchQmBridge/Multiplicity.lean` (`readout_factors`, `multiplicity_bound`, `realizable_iff`, `signs_iff`, `three_needs_four`, `finite_order_suffices`) and `Gauss.lean` (`sign_pair`, `mu4_triple`, `mu4_readout_invariant`, `mu4_readout_values`). Its only import is `WitnessedDifference.GaussianIntQuantumReadout`, used in step 6. The header records a reviewer's count of about 26 percent of code lines equal to a source line.

Differences from the source, as recorded: `three_needs_four` is an iff for all `N` where the source has three instances; the orbit theorems `neg_neg`, `rep_eq_iff`, `orbit_count` are added so that the orbit count is a theorem; `realizable_iff` and `signs_iff` drop the source hypothesis `1 ≤ k`, and `three_needs_four` drops `0 < N`; the derivations are rewritten from the statements; `GaussianInt` of the existing module replaces the source's own type; the `Gauss.lean` polarization and fibre lemmas are not carried.

Named modelling inputs (not Lean axioms): the chosen carrier (indices below `N` with reversal); the chosen readout class (integer-valued, invariance asked below `N` only); the chosen cost measure; the supplied witness pairs `(1, 1)`, `(1, i)`, `(1, −1)` with readout the norm of the sum.

## §6. Limits and What Is Not Claimed

- The comparison class is integer readouts invariant under the one involution `j ↦ (N − j) % N`. Readouts that are not invariant are outside it (`invariance_needed`).
- The Gaussian-integer section is one instance at order 4. OPEN, as recorded: that the real part of a primitive `N`-th root of unity is injective on orbit representatives for general `N` is not carried.
- `finite_order_suffices` states existence of an order; the particular order `2k + 1` is the witness of its construction (proof term) and is named in the header, not in the statement. That order `2k + 1` realizes `k` can be read off `realizable_iff` at `N = 2k + 1`.
- Not claimed: any reading of the readout as a physical measurement; any statement about amplitudes, probabilities or interference; any entropy or rate statement.

## §7. Discrepancies between the DAG Text and the Lean

One attribution point, not a contradiction in the mathematics. The DAG statement says "every k is realized at order 2k+1 (finite_order_suffices)". The conclusion of `finite_order_suffices` is `∃ N, 0 < N ∧ Realizable N k`; the order `2k + 1` is the witness supplied by its construction, not part of what the theorem states. The fact at that order follows from `realizable_iff`. Otherwise every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
