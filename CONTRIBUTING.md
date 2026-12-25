# Genesis reconstruction and local setup

## Hypothesis H review and certificate repair

The [campaign review](dag/derivations/08_spine/hypothesis_h_review/README.md)
maps all 18 original H nodes and records DER-15051, the independent certificate
capacity repair. Build `lake build WitnessedDifference.EngineCertificateBoundary`
and verify its registered receipt with `check_primitive_difference --module
WitnessedDifference.EngineCertificateBoundary --verify-receipt`. Run
`cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_engine_obstruction_gate`
and, with `OMEGA_TEST_LEAN_MUTATIONS=1`,
`cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_engine_certificate_boundary -- --nocapture --test-threads=1`.
The latter executes 341 table comparisons, three malformed-certificate controls
and three semantic mutations in Lean and Rust.
The review distinguishes foreign recorded counters from performed replay and
does not close the H campaign's open obligations.

Omega Codex develops one reviewed piece at a time. Existing files remain in place. The immediate setup step adds no legacy source imports and changes no mathematical claims.

## Product exploration status — 2026-11-14

The user has stopped the separate language/compiler, hardware and S5 experiment
programme. Its purpose is a theoretical support map for Omega Engine, which
remains the priority. The plans moved to `omega_engine_ppo/products_planned/omega_products/` in Anomalon. See the [original planning record](https://github.com/dbccpage/omega_codex/blob/1649d8e876808c92e2251b5a35438ead2dc29954/plans/omega_products/README.md).
Existing S1–S4 work and checks below remain available as historical results and
maintenance instructions. They do not authorize further product development or
physical testing; S5 is parked and there is no scheduled hardware restart.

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
[the admission replay package](dag/derivations/06_wdp/route/README.md).

- Lean: `leanprover/lean4:v4.33.0`, pinned in `lean-toolchain`.
- Lake: the package builds `PrimitiveDifference`, `MirrorNonIdentification`, and `ZeroEquivalence` from `lean4/`.
- Dependencies: Lean core only; no Mathlib or other Lake packages.
- The main build and executable checks use Rust and Lean. The former Python checks were ported to Rust on 2026-11-12 (`code/rust/src/` for the kernels, `code/rust/src/checks/` for the repository checks). The historical scripts under `audit/` are kept as records.
- [Paper operations](omega_engine_applications/omega_codex_apps/codex_papers/README.md) use Python 3.12 for authoring, rebuild, review, and local publication preparation. This tooling has its own entry point and dependencies.
- The OWE-350 presentation-identity comparison was checked in Cubical Agda until 2026-12-25, when it was reconstructed in Lean and `fm/agda` was retired. The statement-level mapping, the Lean owners, and the remaining priced gap are recorded in [the reconstruction ledger](dag/derivations/owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md).
- Rust: one Cargo workspace in `code/rust` (the kernel crate `omega_codex_kernels` and the check crates `code/rust/src/checks/checks_g01` ... `checks_g10` plus `common`). Each former `scripts/X.py` is the bin `X` of one check crate, each former `tests/X.py` the test target `X`. Exact arithmetic (`num-bigint`, `num-rational`); dependencies are fetched by Cargo, so `--offline` needs a filled Cargo cache.
- Local environment: no project dependency on PFP's environment.
- CI: per-PR gates run through local-gate (`anomalon/omega_engine/operations/operations/cicd/gates.toml`); hosted Actions are not used.

The source-bound receipt in `dag/derivations/01_pregenesis/lean_receipts/primitive_difference_verification.json` records the earlier local theorem check. Running the checker normally prints a fresh result without rewriting that receipt.

## PostgreSQL DAG refresh

After committing a DAG slice, run the bounded direct refresh. Paper intake
and embedding backfills remain separate operations.

```powershell
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py sync-dag --revision HEAD
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py build-packet DER-52 --token-budget 3000
```

The [Atlas guide](omega_engine_applications/omega_codex_apps/codex_search/atlas/README.md) covers pinned editions,
shared local connection settings and explicit offline SQLite caches.

## Local commands

Per-PR gate: run `local-gate run` (see `anomalon/omega_engine/operations/operations/cicd/local_ci/README.md`). The REQUIRED gates are the Rust workspace build and the full Lake build when their watched paths change. Fisher changes also require the narrow test-compilation gate in `anomalon/omega_engine/operations/operations/cicd/gates.toml` (the two Fisher test targets with `--no-run`). AutoP S1 changes require its finite execution gate, including its explicitly enabled Lean comparison; that comparison builds its own scoped target. AutoP S2 changes also require `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2`; its gate watches S1 dependencies and the workspace manifests. See [the executable finite profile](code/rust/src/autop/autop_s2/README.md). Other deeper execution checks are opt-in.

From the repository root, with Lean/Elan available:

```text
lean --version
lake build
```

The Rust checks, from the repository root (or from `code/rust` without `--manifest-path`):

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --verify-receipt
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module MirrorNonIdentification --verify-receipt
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module ZeroEquivalence --verify-receipt
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --bin verify_genesis_record --
cargo test --offline --manifest-path code/rust/Cargo.toml --workspace
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g04 --bin generate_tripartite_correspondence_audit
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g05 --bin generate_test_gap_catalog
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --bin gated_execution -- check
```

The real-Lean mutation suites run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (after `lake build`);
`gated_execution record <check.rs>` writes a receipt of such a run (schema /2). The existing
receipts are schema /1: runs of the Python suites the Rust tests replaced, reported as
"recorded under Python, not yet re-recorded in Rust". Do not run `build_dag` bare: it is
stale against the current DAG; use `build_dag --check`. `migrate_dag_to_rust_checks --check`
confirms the DAG names only Rust checks. Archive verification requires the first-publication
commit in Git history; a shallow checkout must obtain that history first.

## Approved S3 AutoP core

The selected flat core and its proof/evidence boundary are described in
[the S3 report](dag/derivations/integration/omega_products_2026-11-13/s3/README.md).
Run its required gate from the repository root:

```powershell
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2 --test s3_conformance -- --include-ignored --test-threads=1
```

This builds the scoped Lean target, runs the independent executable comparison,
checks the source-bound theorem receipt, and rejects semantic definition mutants.
The ordinary workspace test run deliberately ignores the Lean integration test;
the `autop_s3` gate explicitly enables it. `lake build` also builds the core.
The S3 and S4 gates compare their Lean results with the
[current S3 and S4 receipts](anomalon/omega_engine/operations/operations/cicd/receipts/u0_decision_memory/).
S4 checks the Arm image against the [current firmware bundle](anomalon/omega_engine/operations/operations/cicd/receipts/u0_decision_memory/firmware/).
For a new edition, select a fresh receipt directory in the tests and gate catalog,
then run both Lean comparisons with `OMEGA_S4_REVIEW_RECORD_RECEIPTS=1`.
Run both gates again with recording disabled to check the deposited results.
Earlier editions preserve the original checks and firmware build identities.

## Approved S4 software and firmware

The user approved the software package and requested results before physical
testing. See [S4](dag/derivations/integration/omega_products_2026-11-13/s4/README.md) for
the protocol, parts, firmware provenance and staged physical handoff.

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5 -- --include-ignored --test-threads=1
cargo build --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5_firmware --features device --target thumbv8m.main-none-eabihf --release
```

These are required path-scoped gates in addition to S1/S2/S3 and the Rust/Lean
builds. Install the Arm target and fill the locked Cargo cache once before
offline firmware builds. The host workspace excludes the device binary unless
its `device` feature is selected. Tests use explicitly synthetic GPIO and do
not open a USB device. Firmware compilation is not physical execution.

## The discussion loop

1. Document each slice's concrete statements and examples, source provenance, assumptions, dependencies, checks, and limits.
2. Implement and verify slices within the user's authorized objective, and report any gap between the intended and actual result.
3. Ask the user when a slice changes the scope materially, requires an unresolved choice that changes the claim, or reaches an approval the user reserved. The user may discuss a slice with their friend and bring back corrections.
4. Continue to the next in-scope slice after verification. Follow the user's instructions for commits, PRs, review, and merge.

Preserve the historical evidence when a proposal is revised or rejected. Keep cleanup or consolidation within its own authorized scope.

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

The user approved the two-model mirror proposal: identical accessible observations, an exact non-identification theorem, and an extra-observation completion criterion. See [the implementation report](dag/derivations/01_pregenesis/der_04/evidence/mirror_non_identification.md). The four-step lift and the older one-position reconstruction remain deferred. This approval covers that slice only; review its result before choosing the next one.

After `lake build`, run the existing census and also `cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module MirrorNonIdentification`. The finite example is `cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g10 --bin mirror_models --`; the full test command includes its five tests alongside archive, finite-quotient and receipt regressions.

## Deferred torsor comparison proposal

The [research map](dag/derivations/01_pregenesis/foundation_notes/research_map.md#proposed-next-slice-for-discussion-not-implementation) retains the deferred comparison: identity-only, one-object C2 operations, reciprocal S2, and a two-position C2 torsor bridge. The follow-up review specifies singleton-action, automorphism/action, displacement, and assumption-comparison targets. These remain proposals for a later three-way discussion; committing or merging this record does not authorize their implementation. The ten-stick and lifted-state investigations remain deferred.

## Approved zero-equivalence slice

The user approved the bounded quotient bridge described in [zero_equivalence.md](dag/derivations/01_pregenesis/foundation_notes/zero_equivalence.md). It reconstructs E and its quotient, arbitrary-equivalence descent criteria, named-readout obstructions, the four fixtures, the reverse-bridge limit, relabeling invariance, and the static continuation boundary. It imports only PrimitiveDifference and uses the pinned toolchain. No internal evaluator or later Genesis layer is inferred.

The checker has a module-specific axiom policy: only `propext` for the two previous modules, and `propext` plus `Quot.sound` for ZeroEquivalence. It verifies the declared import list and all theorem declarations. The new source-bound receipt is `dag/derivations/01_pregenesis/lean_receipts/zero_equivalence_verification.json`; normal checks do not rewrite it or the earlier receipts.

The next step is the three-way adversarial review of the coarsest-identification theorem and four-case classification. Completing this slice does not authorize torsor implementation or a continuation engine.

## Occurrence ladder slice

Requested by the user on 2026-11-09 as one bounded Genesis/PreWitness
reconciliation with the read-only 19L57G1 `lean4/Derivation` sources at
`45bb09864f9b52ed5ecf66e977ca81f0ed623de7`. See
[dag/derivations/01_pregenesis/occurrence_ladder.md](dag/derivations/01_pregenesis/foundation_notes/occurrence_ladder.md). It adds
`fm/lean/Studies/OccurrenceLadder.lean` (imports PrimitiveDifference and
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
[dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md](dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md). It adds
`fm/lean/Math/InformationTheory/PricedObservation.lean` (no imports; axioms within `propext`, `Quot.sound`), its
receipt, a statement-digest table and a statement-mutation test. Run
`lake build PricedObservation`,
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module PricedObservation --verify-receipt`,
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --bin priced_observation_digests -- --check` and, with
`OMEGA_TEST_LEAN_MUTATIONS=1`,
`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_priced_observation_mutations`.
The Lean slice records the OBL-03 work. The
[DER-340 correspondence record](dag/derivations/03_finite_obstruction/der_340_priced_observation.md#external-obl-04-execution-record)
records the separate OBL-04 closure for the declared finite scope.
Report monotonicity, the LP bound and approximate decoding are outside both closures.

## F2 local-calculus slice

[The source comparison and claim boundary](dag/derivations/09_information/f2_local_calculus.md) cover DER-9125 and DER-9126. Run `lake build`, both registered receipt verifications for `WitnessedDifference.LocalCalculus` and `WitnessedDifference.ActivationScore`, and `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_calculus -- --test-threads=1` with `OMEGA_TEST_LEAN_MUTATIONS=1`. This exercises the actual Lean proofs and exact rational executable comparison. The literal real-valued specialization remains open; review this result before choosing that next slice.

## F2 real-host audit

[The compatibility audit](dag/derivations/09_information/f2_real_host_audit/README.md)
records the inspected hosts, exact adapter obligations, checks and remaining gaps.
Run its two scoped fixtures explicitly with `lake env lean`:
`fm/lean/WitnessedDifference/F2/CompatibilityProbe.lean` (now also a
`WitnessedDifference` Lake root, imported by `F2.RealHostReductions`) and
`fm/lean/ProofChecks/DerivationSources/N09Information/F2RealHostAudit/RejectedHosts.lean`.
Neither is a new registered DER node. Keep the F2 checks
above enabled. No compatible constructed real host was identified under the
current policy; `complete_f2_import` remains false. Review this audit before
choosing a host construction or changing the dependency/axiom policy.

## F2 interval-domain slice

[The interval-domain report](dag/derivations/09_information/f2_interval_domain/README.md)
states the subtype derivative, extension-independence theorem, interior F2 result
and boundary counterexamples. Run this required slice check explicitly:

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_interval_domain -- --include-ignored --test-threads=1
```

The check builds the existing ActivationScore dependency and explicitly compiles
the scoped module, checks all 24 theorem axiom reports and source bindings,
rejects eight mutants, and runs the exact Rust/Lean extension comparison.
The three ignored Lean tests must be enabled; `lake build` alone does not cover
this scoped module. This command is not automatically selected by the shared
`anomalon/omega_engine/operations/operations/cicd/gates.toml` catalog, whose bytes are bound into historical product receipts.
Real-host specialization remains open. The subsequent DER-9127 registration
uses a separate receipt; the original slice evidence remains unchanged.

## F2 interval registration

[DER-9127](dag/derivations/09_information/f2_interval_registration/README.md)
registers the 24 existing scoped theorems, with explicit source/import hashes,
theorem types and axiom dependencies. Run all three suites with Lean enabled:

```powershell
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_registration --test test_f2_interval_domain --test test_f2_calculus -- --include-ignored --test-threads=1
```

Also run the F2 receipt verifications, Rust workspace and Lean builds, DAG/Atlas
checks and graph regressions above. The source remains outside the default Lake
roots, so `lake build` alone does not check it. Historical receipts and the shared
product-gate catalog remain unchanged. Real-host specialization is still open.

## F2 fundamental theorem of calculus

[The scoped FTC report](dag/derivations/09_information/f2_fundamental_calculus/README.md)
states the finite telescope, mesh error bound, refinement theorem and both
conditional FTC directions. Completion, cofinal schedules and uniform local
control are explicit inputs; no real host is constructed. Run:

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_fundamental_calculus -- --include-ignored --test-threads=1
```

This command compiles the scoped dependency and proof, audits all 70 theorem
types/axioms, executes 787 exact Lean/Rust comparison rows and rejects the
specified source and table corruptions. The module is not a default Lake root
or registered DER node. Also run the existing F2 registration/interval/calculus
checks above, both registered F2 receipt verifications, the Rust workspace and
Lean builds, Fisher test compilation and DAG/Atlas regressions. Normal tests
preserve all receipts. Report the results and remaining gaps before proceeding.
