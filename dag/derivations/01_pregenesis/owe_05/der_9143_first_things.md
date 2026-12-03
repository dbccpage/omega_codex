# DER-9143 · The inscription and the supplied two-ended floor

The Genesis manuscript starts from receipt of an inscription and records the admissions needed to discuss it mathematically. Its opaque-token reading neither supplies a singleton nor identifies two typed ends. This slice uses [§§1 and 9 of the archived manuscript](https://github.com/dbccpage/omega_codex/blob/290860dae46550b83032aef2add49f019ffae328/atlas/archive/030_genesis/paper.md) and the existing DER-800 construction. The archive provenance records baseline `0b6c9ace4e70188844b9ecf2272d34faf96ba72d` and the companion proof pin `19L57G1@f1d56c010e6ba10a3b9418bd7cc5953c067250f2`. The reciprocal-witness phrase motivates an exchange-invariant representation. A performed act of witnessing has no role in these proofs. [Eschaton treatment](../../../../atlas/archive/000_genesis/paper/paper.md#mark-and-terms) · [Source provenance](../../../../atlas/archive/000_genesis/003_u1_genesis/source_provenance.json) · [DER-800](../../../../atlas/atlas_claim_ledger.md#der-800).

## The comparison and its admissions

Under the constructive host [OWE-01], quantify over a supplied type `X`. For asserting that `X` has one exchangeable two-ended occurrence, use `TwoPointCarrier X := ∃ a b : X, a ≠ b ∧ ∀ x, x = a ∨ x = b`. The witnesses live in Prop. The comparison keeps the carrier fixed and distinguishes entailments between propositions from constructions that return data. The proposition is invariant under renaming by a bijection. In the partner presentation its maps preserve the supplied partner. Neither comparison treats bounds on field counts as a measure of foundational strength.

`floor_has_two_ends` forgets the supplied partner data by using a representative and its partner as the two distinct ends. `carrier_pair_has_unique_occurrence` constructs a quotient class of pair labels inside a proposition. The two covering cases for each label leave either the given order or its exchange, since a pair's ends are distinct. The valid symmetric irreflexive relation with a covering edge gives the same comparison. `covering_relation_is_distinction` extracts the proposition and shows the relation is exactly inequality pointwise. Conversely inequality on a two-point carrier gives such a relation. Dropping coverage admits three points with inequality and three unordered pairs.

For partner data, the existing `Ends` presentation supplies a total function, freeness, and one-orbit coverage [OWE-203]. Its involution follows from the existing DER-801 theorem. With supplied `DecidableEq X`, `decidable_two_ends_supply_floor` proves `Nonempty (Ends X)` by choosing the opposite of either end inside the proposition. It leaves uniform executable extraction from a bare Prop premise open. Selection of a specific endpoint as data is another task, and self-swap obstructs exchange-invariant selection (DER-800). The stated oriented readout comparison uses a supplied end and equality decisions (DER-802).

## Exact conditional interpretation

The mark `<>` is received from outside a system without outsides. This is a statement about the boundary at which the presentation receives a mark. Receipt gives the mark no special authority and introduces no exterior object into the formal carrier.

The interpretation relation requires both exact spelling and a unique inhabitant of the supplied occurrence type. Given a proof of `TwoPointCarrier X`, it associates the token with the unique class of pair labels up to exchange. Given a floor `p : U0`, it associates the same token with the unique orbit of the supplied partner. Each different string lacks a denotation. The literal token also fails when the two raw Boolean values themselves are offered as candidate occurrences. The Boolean swap still gives a floor with a single orbit. `interpreted_pair_seed_has_unique_occurrence`, `interpreted_seed_has_unique_orbit`, `other_text_has_no_denotation`, and `literal_does_not_denote_on_bool` check these consequences. A policy that licenses supplying the proposition or partner on receipt of the token is a further admission.

`inscription_underdetermines_floor` refutes a classifier `String → Bool` that receives only the literal token and correctly decides whether `Ends X` is inhabited for every supplied `X`. That classifier receives the same input for `Bool`, which has the swapping model, and `Unit`, on which freeness fails. This fixes the precise point where an interpretation or extra input is needed. Before the semantic rule, byte equality can establish spelling. A byte grammar or a custody receipt gives no reason to admit an instance of the floor. OWE-05 remains open.

## Checked declarations and finite comparison

All nine declarations use the namespace `WitnessedDifference.FirstThings`. The three quotient-uniqueness declarations use `Quot.sound`. The other six have empty axiom dependencies. The Lean result about underdetermination ranges over `X : Type` within the supplied host.

The Rust program enumerates all 289 functions and 66,067 binary relations on indexed carriers of sizes zero through four. It checks freeness, coverage and involution for the maps, and symmetry, irreflexivity and a covering edge for the relations. Only the two-element swap and two-element inequality relation pass their respective checks. Dropping freeness changes the two-point coverage count from one to three. The same token is tested on a singleton, a swap, and a four-point free involution with two orbits. Four alternate spellings are refused. The carrier indices and exact byte spellings are explicit inputs to this comparison.

```powershell
lake build +WitnessedDifference.FirstThings:olean
lake env lean lean4/WitnessedDifference/FirstThings.lean
cargo run --offline --locked --manifest-path code/rust/src/tools/first_things_review/Cargo.toml --bin check_floor
```

[Atlas claim](../../../../atlas/atlas_claim_ledger.md#der-9143) · [DAG](../../../derivation_dag.json) · [Lean](../../../../lean4/WitnessedDifference/FirstThings.lean) · [Lean receipt](../evidence/lean_receipts/first_things_verification.json) · [Rust](../../../../code/rust/src/tools/first_things_review/bin/check_floor.rs) · [Finite census](evidence/floor_census.json) · [Scenario reviews](review.md).
