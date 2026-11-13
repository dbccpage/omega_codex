# Genesis reconstruction and local setup

Omega Codex develops one reviewed piece at a time. Existing files remain in place. The immediate setup step adds no legacy source imports and changes no mathematical claims.

## Current environment

The approved finite-route slice adds the explicit `AdmissionReplay` target.
Run `lake build AdmissionReplay`, then
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --bin check_admission_replay --` and
`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_admission_replay`.
The checker builds only this target and its dependencies, prints every adapter
theorem's axiom dependencies into its report, runs the actual Lean walk, and
checks independent finite outputs and rejected mutations. Use `--report PATH`
and `--walk PATH` to save fresh evidence. On Windows hosts with a restricted
default temporary directory, point `TEMP` and `TMP` at a writable directory
under `.lake/` before invoking the checker. See
[the implementation report](research/route/2026-11-06-admission-replay-report.md).

- Lean: `leanprover/lean4:v4.33.0`, pinned in `lean-toolchain`.
- Lake: the package builds `PrimitiveDifference`, `MirrorNonIdentification`, and `ZeroEquivalence` from `lean4/`.
- Dependencies: Lean core only; no Mathlib or other Lake packages.
- Python: 3.9 or newer; verification uses the standard library only.
- Local environment: `.venv`, ignored by Git. No project dependency on PFP's environment.
- CI: archive verification, archive/mirror/finite-quotient/receipt regressions, the Lean build, and receipt-enforced 26-, 19-, and 62-theorem dependency censuses. The Lean job also checks actual compilable theorem mutations.

The source-bound receipt in `docs/primitive_difference_verification.json` records the earlier local theorem check. Running the checker normally prints a fresh result without rewriting that receipt.

## Local commands

Per-PR gate: run `local-gate run` (see `scripts/local_ci/README.md`). The only REQUIRED gates
are `cargo build` for `code/rust` and `lake build`. Deeper checks are opt-in.

From the repository root, with Lean/Elan available:

```text
lean --version
lake build
```

Create a Python environment with a working Python 3.9+ interpreter if one does not already exist:

```text
python -m venv --without-pip .venv
```

On Windows, run the checks using that environment directly; activation is optional:

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --verify-receipt
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module MirrorNonIdentification --verify-receipt
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module ZeroEquivalence --verify-receipt
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --bin verify_genesis_record --
cargo test --offline --manifest-path code/rust/Cargo.toml --workspace
```

On Linux or macOS, the corresponding interpreter is `.venv/bin/python`. CI uses its runner Python. Archive verification requires the first-publication commit in Git history; a shallow checkout must obtain that history first.

## The discussion loop

1. Codex presents one proposed slice with concrete statements and examples, source provenance, assumptions, dependencies, checks, and limits.
2. The user reviews it and may discuss it with their friend.
3. The user brings back corrections and an agreed direction.
4. Codex implements that agreed slice, verifies it, and reports any gap between the proposal and the result.
5. Review the result before choosing the next slice.

This is a working agreement from the user's instruction, not a claim that the current mathematics is final. A proposal can be revised or rejected without deleting its historical evidence. Cleanup or consolidation should be discussed as its own bounded change.

## Proposed first reconstruction slice

Status: **deferred; retained as an earlier proposal**. The user subsequently approved the four-part mirror non-identification slice instead.

Question: What exactly makes a witnessed relation fail to fit on one position?

Read-only source: `19L57G1` at commit `45bb09864f9b52ed5ecf66e977ca81f0ed623de7`, `lean4/Derivation/PrimDiff.lean`, specifically `selfdiff_consistent` and `no_witness_on_subsingleton`. Refresh those pins before implementation if the source changes. The new module already contains the related `irrefl_witness_ne` theorem.

Proposed Lean work:

- Reconstruct the one-position countermodel: a bare asserted binary relation can be a self-relation.
- Reconstruct the obstruction: on a type with at most one inhabitant, an irreflexive relation cannot have a witnessed pair.

Proposed code work:

- Write a small, independent enumeration of the binary relations on one position and two positions.
- Compare bare occurrence, irreflexivity, and symmetry against explicit expected examples.
- Relate these finite examples to the Lean statements without presenting enumeration as a proof for arbitrary types.

Assumptions to discuss: an admitted carrier, a binary relation, the meaning of a witnessed pair, equality, and the no-self-relation law. Symmetry is an optional extra. The comparison is about carrier size under those stated requirements, not a smallest universe.

Expected limits: no Regime, no question evaluator, no persistence mechanism, no physical witnessing claim, and no broad import of `primdiff.py`. The existing 26-theorem module remains in place.

Before implementation, the discussion should settle whether this is the right next question and whether “witnessed pair” here denotes an admitted formal fact or the stronger internally performed event the user wants to investigate.

## Approved mirror slice

The user approved the two-model mirror proposal: identical accessible observations, an exact non-identification theorem, and an extra-observation completion criterion. See [the implementation report](docs/mirror_non_identification.md). The four-step lift and the older one-position reconstruction remain deferred. This approval covers that slice only; review its result before choosing the next one.

After `lake build`, run the existing census and also `cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module MirrorNonIdentification`. The finite example is `cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g10 --bin mirror_models --`; the full test command includes its five tests alongside archive, finite-quotient and receipt regressions.

## Deferred torsor comparison proposal

The [research map](docs/research_map.md#proposed-next-slice-for-discussion-not-implementation) retains the deferred comparison: identity-only, one-object C2 operations, reciprocal S2, and a two-position C2 torsor bridge. The follow-up review specifies singleton-action, automorphism/action, displacement, and assumption-comparison targets. These remain proposals for a later three-way discussion; committing or merging this record does not authorize their implementation. The ten-stick and lifted-state investigations remain deferred.

## Approved zero-equivalence slice

The user approved the bounded quotient bridge described in [zero_equivalence.md](docs/zero_equivalence.md). It reconstructs E and its quotient, arbitrary-equivalence descent criteria, named-readout obstructions, the four fixtures, the reverse-bridge limit, relabeling invariance, and the static continuation boundary. It imports only PrimitiveDifference and uses the pinned toolchain. No internal evaluator or later Genesis layer is inferred.

The checker has a module-specific axiom policy: only `propext` for the two previous modules, and `propext` plus `Quot.sound` for ZeroEquivalence. It verifies the declared import list and all theorem declarations. The new source-bound receipt is `docs/zero_equivalence_verification.json`; normal checks do not rewrite it or the earlier receipts.

The next step is the three-way adversarial review of the coarsest-identification theorem and four-case classification. Completing this slice does not authorize torsor implementation or a continuation engine.

## Occurrence ladder slice

Requested by the user on 2026-11-09 as one bounded Genesis/PreWitness
reconciliation with the read-only 19L57G1 `lean4/Derivation` sources at
`45bb09864f9b52ed5ecf66e977ca81f0ed623de7`. See
[docs/occurrence_ladder.md](docs/occurrence_ladder.md). It adds
`lean4/OccurrenceLadder.lean` (imports PrimitiveDifference and
TorsorAndOperations; axioms within `propext`, `Quot.sound`), its receipt, and a
statement-mutation test. Run `lake build OccurrenceLadder`,
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module OccurrenceLadder --verify-receipt`
and, with `OMEGA_TEST_LEAN_MUTATIONS=1`,
`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_occurrence_ladder_mutations`.
It does not authorize the deferred slices listed in that document.

## Reviewed receipt gate

CI now uses `--verify-receipt` for each module. This compares current source/import
hashes, module identity, theorem names/count, dependency sets, allowed axioms and
the pinned Lean version with the committed receipt. Platform text in `lean --version`
is informational; the version itself must agree. The original no-import receipt
is supported without rewriting it.

`--receipt PATH` explicitly regenerates a receipt and cannot be combined with
verification. Regeneration acknowledges a source change; it does not establish
that a changed theorem preserves its earlier mathematical strength.

The independent finite checks are `cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g10 --bin zero_equivalence_models --`.
Ordinary unit discovery includes their mutation cases. To run the real Lean
removal/weakening regressions on Windows, set `OMEGA_TEST_LEAN_MUTATIONS=1` and run
`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --test test_lean_receipts`. CI runs those
mutations in the Lean job; the offline archive job does not require Lean.

## Priced observation slice (Codex slice C)

Agreed by the user on 2026-11-10 as ticket OBL-03 (decisions CODEX-C option A and
CODEX-C-SLICE): Lean for GEN-WDP-47, section 14.6 of the WDP text at `2362584`. See
[docs/priced_observation.md](docs/priced_observation.md). It adds
`lean4/PricedObservation.lean` (no imports; axioms within `propext`, `Quot.sound`), its
receipt, a statement-digest table and a statement-mutation test. Run
`lake build PricedObservation`,
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module PricedObservation --verify-receipt`,
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --bin priced_observation_digests -- --check` and, with
`OMEGA_TEST_LEAN_MUTATIONS=1`,
`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_priced_observation_mutations`.
It does not authorize OBL-04 (the Rust comparison over the declared family) or the
report-monotonicity, LP-bound and approximate-decoding parts it lists as not attempted.
