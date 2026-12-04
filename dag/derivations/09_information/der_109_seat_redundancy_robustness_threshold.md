---
id: "DER-109"
code: "L57-SEAT-REDUNDANCY-ROBUSTNESS-THRESHOLD"
title: "Seat Redundancy Thresholds: Knowledge as a Separating-Seat Count, Replacement and Deletion Robustness at k+1, Removal, Extension and Relabel Witnesses"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ObserverRedundancy"
lean_file: "fm/lean/Math/WitnessedDifference/ObserverRedundancy.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_observer_redundancy_verification.json"
parents:
  - "OWE-01"
  - "DER-43"
  - "DER-59"
  - "TFQ-0553"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_observer_redundancy_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-109: Seat Redundancy Thresholds: Knowledge as a Separating-Seat Count, Replacement and Deletion Robustness at k+1, Removal, Extension and Relabel Witnesses

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction. A finite, decidable count (the number of seats that separate two points) is shown to be exactly the threshold for a stated robustness property. It is not a statement about any real institution, committee or apparatus, not an operational specification and not a performed witnessing.

**The model.** The carrier is a list `D : List Nat`. A seat is a position in a list `Q` of presentations `Nat → Nat`. `SigEq Q x y`: all seats agree on the pair. `Knows D Q q`: on `D`, the question `q` is determined by the joint answers of the seats. The redundancy of a pair is

    redundancy Q x y = number of seats p of Q with p x ≠ p y.

Two grammars of change, with the count `k` as their only cost: `Repl k Q Q'` (same length, at most `k` seats replaced, each by an arbitrary presentation) and `Del k Q K` (at most `k` seats deleted).

**What is derived.**

1. Redundancy is additive over append, symmetric and at most the number of seats.
2. `Knows D Q q` holds iff every `q`-separated pair of `D` has positive redundancy; and iff `q` factors on `D` through the joint answer list.
3. **The threshold (a minimum).** Task: keep `Knows D · q` for a fixed question `q` and carrier `D`. Comparison class: every family reachable by `Repl k`, respectively by `Del k`. Cost measure: the number of seats changed or deleted, each costing 1. Statement: every reachable family still knows `q` iff every `q`-separated pair of `D` has at least `k + 1` separating seats. So the least number of seat changes that can break knowledge is the least redundancy over `q`-separated pairs.
4. Removal: the kept seats `K` of `K ++ R` know `q` iff each separated pair has more separating seats in `K ++ R` than in `R`.
5. Extension: given knowledge on `D`, knowledge on `D ++ [x]` holds iff `q` is constant on the class of `x`.
6. Negative fixtures on `[0, 1, 2, 3]` with seats `[parity, half]` (§2, step 5).

## §2. Derivation

Step 1 (the count). `redundancy_append`: `redundancy (Q ++ R) x y = redundancy Q x y + redundancy R x y`. `redundancy_symm`. `redundancy_le_length`: `redundancy Q x y ≤ Q.length`. Positivity is `redundancy_pos_iff` and `redundancy_pos_iff_not_sigEq`.

Step 2 (knowledge as a count). `knows_iff_redundancy`: `Knows D Q q ↔ ∀ x ∈ D, ∀ y ∈ D, q x ≠ q y → 0 < redundancy Q x y`. `knows_iff_factors`: `Knows D Q q ↔ ∃ f : List Nat → Nat, ∀ x ∈ D, f (sigList Q x) = q x`, with the factoring map built by list search.

Step 3 (the threshold). `robust_iff`:

    (∀ Q', Repl k Q Q' → Knows D Q' q) ↔ ∀ x ∈ D, ∀ y ∈ D, q x ≠ q y → k + 1 ≤ redundancy Q x y.

`deletion_robust_iff`: the same with `∀ K, Del k Q K → Knows D K q` on the left. For necessity the replacement is built by a constant `0` on each separating seat (`blunt`), and for deletion by dropping the separating seats (`agreeing`).

Step 4 (removal and extension). `removal_iff`: `Knows D K q ↔ ∀ x y ∈ D, q x ≠ q y → redundancy R x y < redundancy (K ++ R) x y`. `extension_iff` (hypothesis `Knows D Q q`): `Knows (D ++ [x]) Q q ↔ ∀ y ∈ D ++ [x], SigEq Q x y → q x = q y`.

Step 5 (negative fixtures).

- `robust_parity_half`: `[parity, half]` knows the identity under `Repl 0` and not under `Repl 1`; the duplicated family `[parity, half, parity, half]` survives `Repl 1` and not `Repl 2`. The thresholds are exactly 0 and 1.
- `parity_replaced_breaks`: `Repl 1 [parity, half] [fun _ => 0, half]` and the result does not know the identity.
- `deletion_parity_half`: the deletion analogue of `robust_parity_half`.
- `removal_count_not_necessary`: `[id]` knows the identity on `[0, 1]`, yet the pair does not have redundancy 2 in `[id] ++ [const 0]`. The count is sufficient for every removal of that size and is not necessary for a given one.
- `extension_breaks`: `[half]` knows `parity` on `[0, 2]` and not on `[0, 2] ++ [1]`.
- `relabel_can_be_harmless`, `relabel_can_break`: composing the parity seat with the involution `swap02` keeps knowledge of the identity; with `swap12` it breaks it. `relabel_not_decided_by_counts`: the two relabelled families have the same length and the same per-seat separated-pair total (`pairSepTotal`), so bijective relabelling is not decided by counts.

## §3. Lean Correspondence

Module `WitnessedDifference.ObserverRedundancy` in `fm/lean/Math/WitnessedDifference/ObserverRedundancy.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_observer_redundancy_verification.json`: the receipt records 35 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 17; none: 13; propext: 5. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 35 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `redundancy_append`
- `redundancy_symm`
- `redundancy_le_length`
- `knows_iff_redundancy`
- `knows_iff_factors`
- `robust_iff`
- `deletion_robust_iff`
- `removal_iff`
- `extension_iff`
- `robust_parity_half`
- `deletion_parity_half`
- `parity_replaced_breaks`
- `removal_count_not_necessary`
- `extension_breaks`
- `relabel_can_be_harmless`
- `relabel_can_break`
- `relabel_not_decided_by_counts`

Supporting statements bound to the node: `sigEq_iff_sigList`, `sepCount_le_one`, `sepCount_eq_zero`, `sepCount_eq_one`, `redundancy_cons`, `redundancy_pos_iff`, `redundancy_pos_iff_not_sigEq`, `duplicate_counts_twice`, `duplicate_knows_inert`, `repl_mono`, `redundancy_le_repl`, `repl_blunt`, `sigEq_blunt`, `del_mono`, `redundancy_le_del`, `del_agreeing`, `sigEq_agreeing`, `sigEq_symm`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core as host logic.
- from `DER-43` (derives): Same observer-family vocabulary: reports determined by family answers; here counted by separating seats.
- from `DER-59` (derives): Joint-report kernel and fiber-constancy reading of knowledge, restated locally as determination by seat answers.
- from `TFQ-0553` (derives): Observer resolution kernels; seat counts refine which pairs a family separates.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, `research/institution_forces/lean/ResearchInstitutionForces/{Joint,Robust,Staleness}.lean`. The module is core-only with no import and defines the minimal local `SigEq` and `Knows`. The reconstruction follows the source closely: the carried statements, their structure and their derivations are those of the source, with local definitions in place of the source imports. It is not an independent rebuild, and agreement of the Lean checks with the source is not independent evidence for the source results.

The module header states that the carried declarations and their derivations follow the source ones closely (mostly the same statements and structure, with local definitions substituted for the source imports), and that "this is not an independent rebuild". New here: the local `SigEq`, `Knows`, `sigList`, `knows_iff_factors`, the fixtures `parity_replaced_breaks`, `deletion_parity_half`, `removal_count_not_necessary` in its stated-reading form, `relabel_not_decided_by_counts`, and the threshold statement.

Differences from the source, as recorded: `Knows` is defined by determination, not as `FactorsOn` of the source's joint presentation; the Boolean `robustB` and its correctness theorem, the target admission, seat corruption and the ballot results are not carried.

Overlap: the local `SigEq` and `Knows` overlap with those of DER-101 (`WitnessedDifference.FamilyKnowledge`). Nothing is imported from it and agreement of the two sets of definitions is not stated. The edges from DER-43, DER-59 and TFQ-0553 record shared vocabulary; `ObserverResolution` and `ObserverAdapterCompleteness` are not imported.

## §6. Limits and What Is Not Claimed

- The threshold is exact for the two stated grammars and the unit seat count only. It says nothing about weighted seats, correlated failures, or changes that must be consistent across seats.
- Seats are list positions. A duplicated presentation counts twice (`duplicate_counts_twice`) although knowledge does not see the duplication (`duplicate_knows_inert`). The robustness count therefore assumes duplicated seats fail independently; one source feeding both copies would make the count overstate robustness. That independence is an input, not a result.
- Replacement ranges over all `Nat → Nat`; that quantifier is the metatheory's.
- OPEN/OWED, as recorded: no cost model other than the seat count; no probabilistic or correlated-failure model; no link to the sibling module DER-101.
- Not claimed: any statement about real committees or apparatus; any entropy or rate statement.

## §7. Discrepancies between the DAG Text and the Lean

One provenance wording point, not a contradiction in the mathematics. The DAG statement calls the module a "core-only reconstruction" of the three source files; read it as a reconstruction that follows the source closely (§5). The Lean module header is more specific: the carried declarations and their derivations follow the source closely and the header says the module "is not an independent rebuild". Every theorem name in the DAG statement is declared in the Lean file and the statements read for this paper agree with the DAG wording.
