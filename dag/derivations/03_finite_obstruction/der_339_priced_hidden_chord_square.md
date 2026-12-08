---
id: "DER-339"
code: "WDP-BINARY-PRICED-HIDDEN-CHORD-REPAIR"
status: "DERIVED"
parents:
  - DER-338
  - DER-340
  - OWE-01
  - OWE-03
lean_module: "WitnessedDifference.PricedHiddenChordSquare"
lean_theorems:
  - "repairCorrect_iff_correct"
  - "cheapest_adaptive_policy"
  - "adaptiveOpt_eq_cheapest"
  - "equal_unit_total_optimum"
rust_oracle: "code/rust/checks/checks_g08/src/chord_square.rs"
test_tiers:
  unit: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  integration: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  e2e: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  mutation: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-339: Least worst-case observation cost for a hidden-chord repair

- **Statement** When both hidden chord completions are feasible, leaf repair correctness agrees with `PricedObservation` leaf decoding on the hidden state (`repairCorrect_iff_correct`), every valid adaptive policy pays at least the cheapest instrument price (`cheapest_adaptive_policy`, `adaptiveOpt_eq_cheapest`), and when both minimum edits cost `1` in that same unit, total worst-case observation plus repair cost equals cheapest read price plus `1` (`equal_unit_total_optimum`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `S2_symmetric_closure` (`OWE-01`, `OWE-03`), extending `DER-338` and `DER-340`. Task: select a valid minimum-cost repair edit for both feasible chord completions; comparison class: finite deterministic adaptive read trees on the three non-mutating instruments (allowing repeated reads); cost measure: worst-case summed state-independent read price (plus `1` unit edit cost when equal to `1`).

- **Discharges / Extends** Composes `DER-338` disjoint repair feasibility with `DER-340` adaptive Bellman pricing (`adaptiveOpt_eq_cheapest`), exhaustively matched across 10,584 Rust instances.

- **Counterexamples / Excluded Scope** Adding a cheaper constant-answer read leaves both completions unseparated and cannot achieve the optimum; `120` boundary pairs with at least one infeasible completion violate the both-feasible requirement and are rejected by adaptive repair search.

- **Lean / Rust / Receipt Pointers** [PricedHiddenChordSquare Lean](../../../fm/lean/Math/WitnessedDifference/PricedHiddenChordSquare.lean) · [Lean receipt](evidence/lean_receipts/PricedHiddenChordSquare.verification.json) · [PricedObservation Lean](../../../fm/lean/Math/InformationTheory/PricedObservation.lean) · [Chord-square Rust](../../../code/rust/checks/checks_g08/chord_square.rs) · [Editable chord-square Rust tests](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs)

countermodel: A zero-read leaf policy fails `repairCorrect_iff_correct` because the two completions share no valid edit (`no_common_edit`), and a cheaper uninformative constant-answer probe fails to shrink the ambiguity set while adding positive cost.

obstructs: Zero-cost constant probes and leaf-only policies cannot resolve hidden-chord repair, bounding optimal worst-case observation cost below by the cheapest separating instrument price.

## §1. Mathematical Statement

The historical `atlas/atlas_claim_ledger.md#der-339` account states the result for DER-339 in the [DAG JSON](../../derivation_dag.json). DER-338 supplies the hidden-chord repair task and
DER-342 supplies its exact edit costs. The decision-tree and path-cost model
comes from [DER-340](der_340_priced_observation.md) and its [PricedObservation module](../../../fm/lean/Math/InformationTheory/PricedObservation.lean) at Omega
Codex revision `910154fbadfc1de9734452de53a3b0eb50881e88`. Its source SHA-256 is
`5be31df843a1369d9d6b57c0c8615df596b68393743c4700d835c0d406d54d1d`.
Both direct imports are bound by the new receipt. No legacy code is copied.

The task fixes the outer labels and edit mask and requires one minimum edit
for each of the two hidden completions, both assumed feasible. The comparison class is all finite
deterministic adaptive read trees on the three instruments, including repeated
reads. Each instrument has a state-independent natural-number price. Reads
do not change the state. The observation cost is the maximum over the two
completions of the summed read prices along their respective paths. The Rust
grid uses positive prices. The Lean bound also holds at zero prices. The
least worst-case observation cost is the cheapest instrument price. When both
minimum edits cost one in that same unit, the least worst-case total is the
cheapest read price plus one.

## §2. Formal Proof Correspondence

1. `repairCorrect_iff_correct` connects leaf repair correctness to the existing
   `PricedObservation` criterion with the hidden state as the question. An
   empty leaf imposes no condition. On a leaf whose states all coincide, a
   minimum edit exists by feasibility. Two different states cannot share a
   successful edit by DER-338. Thus this specialization needs no tie-break
   between equally cheap edits.
2. `every_repair_policy_pays` rules out a leaf at the root. The first read
   alone contributes at least the least instrument price on both paths.
3. `readOnce_has_decoder`, `readOnce_correct`, and `readOnce_cost` show that
   any one read distinguishes the states, admits a decoder returning a
   minimum edit, and costs exactly its price. `cheapest_adaptive_policy`
   pairs this attainment with the lower bound. `adaptiveOpt_eq_cheapest`
   establishes that the generic priced-observation model yields the same value.
4. `equal_unit_total_optimum` adds one to the worst-case read cost when each
   completion has minimum edit cost one in the same unit.

The [Lean module](../../../fm/lean/Math/WitnessedDifference/PricedHiddenChordSquare.lean)
and [receipt](evidence/lean_receipts/PricedHiddenChordSquare.verification.json)
contain nine public theorems, each using `propext` and `Quot.sound`.

## §3. Computational Complexity / Mechanics

The Rust test target contains the direct search and uses the shared
[chord-square module](../../../code/rust/checks/checks_g08/chord_square.rs)
for the fixed graph and parity calculations.

The [Rust test target](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs) compares adaptive search against the formula and the census (historical Lean census path: `lean4/PricedHiddenChordSquareCensus.lean`) on their stated domains.

Rust gets the complete minimum-edit sets by direct vertex-label search, then
searches the three read choices and both answer branches recursively. A leaf
is valid when every remaining completion shares a minimum edit. Along a path,
a repeated deterministic read would return a known answer. Removing it
preserves the selected edit and reduces that path's positive read cost. Thus
the search can restrict each instrument to at most one read per path.

All 10,584 comparisons matched both the optimum price and all tied cheapest
first reads. The counts at observation prices 1, 2, and 3 were 7,448, 2,744,
and 392. The counts with one, two, or three cheapest first reads were 5,880,
3,528, and 1,176. The search rejected all 120 pairs with an infeasible
completion in a boundary run at prices `(1,1,1)`. A cheaper constant-answer
read was included in a separate control and did not attain the optimum.
The live Lean check compares the generic `adaptiveOpt` with direct Rust
search for all 27 triples on the DER-338 equal-cost fixture.

```text
lake build +WitnessedDifference.PricedHiddenChordSquare
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.PricedHiddenChordSquare --verify-receipt
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_editable_chord_square --test test_check_chord_square_repair_census -- --include-ignored --nocapture
```

## §4. Falsification Criteria / Negative Controls

The 120 pairs with an infeasible completion test the two-feasible boundary.
A separate fixture adds a cheaper constant-answer instrument and checks that
it cannot attain the optimum on that instance.
