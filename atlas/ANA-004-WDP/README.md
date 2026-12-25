# The Witnessed Difference Programme (`ANA-004-WDP` — Downstream Analytic/Physical Companion)

> **2026-12-25 Consolidation Notice:** The finite foundational nucleus of WDP (`O`, `Factors`, `Joint`, `ZeroEquivalence.Kernel`, `CyclePeriod`, `FiniteLiftObstruction`, discrete `ℓ¹` certificates, and the 7 zero-Mathlib Lean modules migrated to `fm/lean/Math/WitnessedDifference/`) is now canonically consolidated in [`atlas/ANA-000-ONE-ALEPH/`](../ANA-000-ONE-ALEPH/paper.md) and `fm/lean/` (see [MIGRATION_LEDGER.md](../ANA-000-ONE-ALEPH/MIGRATION_LEDGER.md)). Redundant archive blobs (`code/merged*`, `levels/`, `docs/03_deletion_and_archive/`, `docs/source_archive/`, `lean4/axioms/`, and 111 duplicate/migrated `.lean` files) have been retired (recoverable from Git history). This directory retains the downstream Mathlib-backed Lean companions (12 files in `lean4/WitnessedDifference/`), unique written proofs in `docs/{01_substantiated,02_requiring_derivation,04_roadmap_and_gaps}`, reference scripts, and the full v2.4.5 monograph.

- **Level ID:** `ANA-004` (resolves the formerly tentative `ANA-004` slot; **the Anomalon Cosmos reconstruction stops here at WDP**)
- **Canonical Reading Path:** [Cosmos Index](../README.md) · Previous: [`ANA-003-GEN`](../ANA-003-GEN/paper.md) · Unified Ledger: [`../CLAIM_LEDGER.md`](../CLAIM_LEDGER.md) · Estate Inventory: [`../ESTATE_INVENTORY.md`](../ESTATE_INVENTORY.md) · Reading Path Epilogue: [06 · What the model supplies](../../../../experiments/0_u0_u1_genesis_results/reading_path/06_what_the_model_supplies.md)
- **Toolchain Fence:** `ANA-004-WDP/lean4/` pins `leanprover/lean4:v4.35.0` and Mathlib `56a005855e` (per [`lean4/lean-toolchain`](lean4/lean-toolchain) and [`lean4/lakefile.lean`](lean4/lakefile.lean)), separate from the `v4.33.0` `Init`-only Cosmos spine (`ANA-000`..`ANA-003`).

Current Lean for the former `fm/lean/Tfqm`, `fm/lean/AnomalonCosmos/WitnessedDifference`, and `fm/lean/AnomalonCosmos/WdpReasoning` sources is `fm/lean/Aleph` (toolchain `leanprover/lean4:v4.33.0`). The Mathlib-backed `AlephExternal` companions live in `fm/lean/Aleph/AlephExternal`; `Tfqm` remains in `fm/lean/Math/Tfqm`. The `lean4/` package remains that dated edition. It is not the current Aleph implementation.

Start with the [table of contents](CONTENTS.md) or [YAML map](contents.yaml).
The contents cover the chapters, appendices, companion paper, claim ledgers,
and proof and code collections. The [WD2 companion paper](docs/01_substantiated/wd2_finite_distinction_carriers.md)
develops finite-state refinement and minimal behavioral quotients. Its
[standalone evidence edition](docs/03_deletion_and_archive/source_archive/wd2_standalone/README.md)
preserves the earlier claims and checks alongside the later WDP ledger.

With PyYAML installed, run this from the WDP directory to export individual
Markdown reading files and their index into a new directory.

```sh
python scripts/export_reading_sections.py --output-dir /tmp/wdp-reading-sections
```

To update the linked contents after editing the YAML map, run the script with
`--update-contents`. The full manuscript supplies the text and citation anchors.

[The mechanism inventory](witnessed_difference_programme.md#mechanism-inventory) defines the
internal papers within this single publication. The current adversarial pass
corrects confirmed claim and implementation defects; it does not certify every
statement or replace the explicitly scoped reproduction records below.

Jeremy H. Carroll · edition 2.4.5 · 2026-10-16

Edition 2.4.5 adds [executable certificate refinement](docs/01_substantiated/derivations/executable_reasoning_refinement.md)
and formal graph transport to the reasoning calculus. Seventeen new Lean
theorems connect concrete checkers to the abstract semantics; Python and Rust
export certificates for independent kernel replay. The
[refinement receipt](manifests/executable_reasoning_refinement.json) records the
scoped execution. Whole-program foreign-language equivalence and broader WDP
interpretation remain open.

The 2.4.1 editorial correction separated mathematical status, formalization scope
and paired reproduction status; corrected the dated evidence inventory; and
added a bibliography and proof-supplement guide to the PDF. The present
clearance pass makes the signed-weight, empirical-table and observation-budget
premises explicit and withdraws an unsupported MUB6 moduli-classification claim.
It retains the written finite theorems and six internal papers. The current edition remains an unpublished correction candidate,
not a new full Lean/Rust or whole-suite certification. See the
[change log](witnessed_difference_programme_change_log.md).
The Python distribution now has software version 2.4.5.

The archive holds the [manuscript source](witnessed_difference_programme.md).
The historical checksums describe the earlier deposit and include its
removed PDF. The deposit checks below expect that release layout.

The central result concerns an
explicit report map and protected question: a report preserves the answer
exactly when the answer is constant on each report fiber. Linear repair
systems and finite observation problems give concrete instances.

## Four-Quadrant Epistemic Structure

To ensure that human researchers and automated agents can immediately distinguish what is proved from what is open or archived, the programme is organized into a four-quadrant structure (see the master [QUADRANT_INDEX.md](QUADRANT_INDEX.md) and [docs/README.md](docs/README.md)):

1. **Quadrant 1: Substantiated Assets (`docs/01_substantiated/`)**: Formally proved theorems, current Lean in `fm/lean/Aleph`, the dated `lean4/WitnessedDifference/` package, verified Python modules (`code/witnessed_difference/`), passing tests, and confirmed claim ledgers (`witnessed_difference_programme_claim_ledger.md`, `wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md`).
2. **Quadrant 2: Requiring Derivation (`docs/02_requiring_derivation/`)**: Open derivations, active conjectures, the [Five Outstanding Derivations](docs/02_requiring_derivation/five_outstanding_derivations.md), Meron field limit derivations (`docs/02_requiring_derivation/meron_field_limit_derivations/`), the [affine thickening conjecture](docs/02_requiring_derivation/affine_thickening_conjecture.md), and [WD2 open general targets](docs/02_requiring_derivation/wd2_open_targets.md).
3. **Quadrant 3: Archive**: the [standalone WD2 evidence edition](docs/03_deletion_and_archive/source_archive/wd2_standalone/README.md) and earlier source packages.
4. **Quadrant 4: Roadmap and Gaps (`docs/04_roadmap_and_gaps/`)**: The [Genesis bridge obligations](docs/04_roadmap_and_gaps/genesis_bridge_register.md) (`GEN-WDP-O01` through `GEN-WDP-O05`), DAG gate alignment (`PG-WDP-GENESIS-BRIDGE-OBLIGATIONS`), and long-term continuum limits.

The [claim ledger](witnessed_difference_programme_claim_ledger.md),
[current evidence guide](docs/01_substantiated/current_claim_evidence.md),
[change log](witnessed_difference_programme_change_log.md) and
source errata (deleted with the third quadrant; in git history) distinguish written results,
selected formalizations, executable checks and retained historical claims.
Code correctness does not supply a physical interpretation or authorize an
action. Proposal, evaluation and authorization have separate inputs and roles.

The 2026-10-11 checks replayed the 50-module/691-declaration core audit,
115 observation tests and all 12 stored observation certificates. The changed
status notebook replayed from both supported working directories; the other
nine notebook receipts remain historical. The 2026-10-12 typesetting pass
produced a 278-page PDF with zero missing-glyph warnings and zero overfull boxes. The builder
refuses to replace the PDF while either warning remains. Full Mathlib/Rust
and whole-suite deposit verification are not established by those records.
The 2026-10-13 completion-module compatibility replay is separately scoped in
[Appendix O.1](witnessed_difference_programme.md#o1-relative-continuity-closes-the-realized-image):
two unchanged modules on Lean 4.34.0, not a full build at the pinned versions.

## Guarded schedule classification

[Appendix P.22](witnessed_difference_programme.md#p22-exact-topology-and-coherence-thresholds-for-paired-count-guards)
classifies the full legal schedule complex for paired removals and additions
on one count key. For `1 <= c < n`, it has the homotopy type of the real
no-`(c+1)`-equal arrangement complement; at `c = n-1` it is a sphere.
The [complete proof](docs/01_substantiated/guarded_schedule_topology.md) and
[verification record](docs/01_substantiated/guarded_schedule_topology_verification.md) separate
the written topological theorem, 37 new Lean theorems and bounded executable
checks. General guards and question-preserving execution quotients remain open.

[Appendix P.23](witnessed_difference_programme.md#p23-sparse-integral-transport-and-polynomial-bounds-at-fixed-degree)
constructs explicit integral maps with `p i = id` and
`i p - id = d H + H d`. Its
[minimum-sweep construction](docs/01_substantiated/sparse_guarded_chain_transport.md) evaluates
sparse inputs without enumerating the execution complex, with polynomial
computation and certificate-size bounds at fixed degree. The earlier
first-descent version is retained separately. Reconstructed fillings have an
independent local boundary checker; no empirical search speedup is claimed.

## Reproduce checks

Two reproduction profiles are supported, reflecting the clean separation between standalone Python/Lean logic and surrounding-repository native solver acceleration:

### Profile A: Standalone Archive-Only Replay (Pure Python & Core Lean)
This profile reproduces from a clean archive extraction without access to the developer's surrounding checkout:
- **Environment:** Python 3.12 with `dev` dependencies in `pyproject.toml`, and Lean 4.33.1.
- **Python Execution:** Pure Python observation, linear algebra, and quantum mechanics suites execute in standalone mode. When native binaries are absent, functional evaluators gracefully refuse with typed status `NO_RULE` (never falsely claiming certificate rejection or crashing).
- **Core Lean Replay:** Standalone core-only spine verification:
  ```sh
  python scripts/verify_finite_derivations.py --lean /path/to/lean-4.33.1/bin/lean
  python scripts/freeze_current_evidence.py --check
  python scripts/verify_release.py --check
  ```

### Profile B: Selected Native and Surrounding Repository Checks
This profile builds the native exact-functionals adapter and exercises selected
observation, recovery and image-completion paths. It is not a full-suite replay:
- **Environment:** Requires checkout within the surrounding repository workspace due to path dependencies in `code/rust/Cargo.toml` (`omega_functional` and `omega_solvers` located in `omega_engine/crates_rs/`).
- **Build & Execution:**
  ```sh
  cargo build --manifest-path code/rust/Cargo.toml --bins
  export WDP_FUNCTIONALS_BIN="$PWD/code/rust/target/debug/evaluate_wdp_functionals"
  python -m pytest -q -o addopts= code/unit_tests/test_finite_observation.py code/unit_tests/test_calibrated_recovery.py code/unit_tests/test_joint_recovery.py
  python -m pytest -q -o addopts= code/tests/test_distinct_image_completion.py
  python scripts/regen_sha256sums.py --check
  ```

The three observation/recovery files above passed 115 cases in the selected
2026-10-13 Python 3.12.14 replay. That receipt is independent of the native
build and of other test files; it does not certify all adapter paths.

If `CARGO_TARGET_DIR` is set, use its binary directory instead. The native
adapter checks exact rational input, source-bound certificates and zero
authority. CODA's use cases inject this adapter into the domain; direct Layer 1
calls must supply an evaluator explicitly. This is trusted operator
configuration, like the authority keyring; proposal data cannot select it.
The seal does not protect against code running inside the same interpreter.
A missing or unbuilt executable produces a typed refusal (`NO_RULE`), not a
mathematical refutation (`CERTIFICATE_MISMATCH`).
The process is checked against the caller's wall-clock budget while running;
its simplex pivot limit is a separate bound.

The source inventory at base revision `096551f4f` contains 102 Lean files
under `lean4/`, including 100 modules. The dated 2026-10-08 standalone audit
covers 50 core-only modules and 691 selected declaration reports; later scoped
audits remain separate. Appendix D.1 distinguishes these quantities from the
29 exact canonical theorem bindings and from successful paired replays. It does not cover the full Mathlib package. A stored axiom report does not establish a fresh build
of the full package. `manifests/coverage.json` is a partial historical
report, not evidence of 95% current coverage. The withdrawn generated swarm
receipt is retained only in the source archive.

The review report (`docs/review_20261008.md`, not present in this checkout) records the corrections, verification
scope and the earlier proposal now treated in Appendix X.

## Scope and next question

The conditional quantum constructions start from declared scalar, tensor,
positivity and readout assumptions. They do not select quantum theory from
all surviving models. The question-preserving encoding experiment retains a
direct-checker baseline and demonstrates no cochain efficiency advantage.

[Appendix X](witnessed_difference_programme.md#appendix-x--calibrated-reports-finite-recovery-and-observation-cost) supplies a finite reduction of calibrated interval reports,
a sound recovery-or-abstention checker, and robust observation-cost bounds.
Exact cost claims require full report realizability; outer error bounds alone
supply conservative bounds. A shared-noise example shows why this distinction
is necessary. Units and error radii must be transported together.

[Reproduction instructions](code/calibrated_recovery/README.md) cover the exact
finite certificates, parser controls and six core Lean lemmas. Physical
calibration and source authentication remain supplied premises.

[Appendix Y](witnessed_difference_programme.md#appendix-y--exact-recovery-costs-from-joint-report-supports) retains correlated errors through explicit joint supports. It derives
fixed and adaptive costs, establishes the existence of finite cost witnesses,
and constructs such witnesses for finite unions of rational affine segments.
The [joint-support reference](code/joint_recovery/README.md) reuses the existing
cost checker. Its shared-error example has exact cost 2; its marginal product
enclosure has infinite cost. These new proofs are written, not Lean formalizations.

The next proposed target is a finite reduction for affine supports thickened
by bounded independent measurement error. One reading then leaves a range of
latent parameters, so Appendix Y's finite-fiber argument needs a replacement.
That derivation has not been started.

## Licenses and provenance

Paper, figures and documentation: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Python, Lean and release tooling: Apache 2.0. The packaged Rust crate declares
PolyForm Noncommercial 1.0.0; see [its license](code/rust/LICENSE).
Retained sources preserve their original notices and are subject to the
source errata that left the tree with the third quadrant (git history keeps them).

The earlier published v0.5.0 deposit is [10.5281/zenodo.23114399](https://doi.org/10.5281/zenodo.23114399),
in the [version family](https://doi.org/10.5281/zenodo.22880466). This correction
has no assigned version DOI and has not been republished by these edits.


## Witnessed reasoning edition, 2026-10-16

The [inference calculus](docs/01_substantiated/derivations/witnessed_reasoning_calculus.md)
connects an explicitly admitted distinction regime to sound Horn inference,
original graph-path witnesses, conservative learned facts and report-based
limits. §14.8 now states the actual target-separating collision hypothesis.
See the [supplementary claim ledger](witnessed_difference_programme_claim_ledger.md#reasoning-supplement-2026-10-16)
and [verification receipt](manifests/witnessed_reasoning_verification.json).
General source refinement, dynamics, physical reconstruction and institutional
interpretation remain open in the reconciled planner. This is not a claim that
every derivation in the research programme has been completed or published.

The [proposal fidelity archive](../ANA-050-PFP/README.md) points here for the report that preserves a difference; it does not replace this programme.

---

## Anomalon Cosmos Handoff, Stepwise Transitions, and Unified `(x, y)` Example

This terminal section integrates `ANA-004-WDP` (Edition 2.4.5) into the canonical [`ANA-000`..`ANA-004`](../README.md) reconstruction without modifying the mathematical status of the 154 canonical WDP rows in [`witnessed_difference_programme_claim_ledger.md`](witnessed_difference_programme_claim_ledger.md) or the 75-row [`genesis_bridge_register.md`](docs/04_roadmap_and_gaps/genesis_bridge_register.md). Every claim separates **(1) formal distinction**, **(2) structural obstruction**, **(3) operational specification**, and **(4) performed witnessing**.

### Stepwise Transitions into WDP (`Terms` at First Need)

| Transition | (1) Old Report | (2) Failed Demand | (3) Counterexample Exposing Failure | (4) Proposed Change (`Terms` at First Need) | (5) Argument That the Change Works |
| --- | --- | --- | --- | --- | --- |
| **W1. Report Fibers -> Linear Repair `Q^1` / `H^1`** | Unanchored `C^1` edge differences `d_0 f` (`[0, 0, 0]`) or raw defect vector `h`. | Recover `f(0)` (`Task::ValueAtZero`) from `C^1` differences alone, or erase a cycle discrepancy via `d_0 g`. | `(x, y)` = `([0, 0, 0], [1, 1, 1])` share `R(x) = R(y) = edges([0, 0, 0])` while `A(x) = 0 != 1 = A(y)` (`question_preserving_encoding`); 3-cycle `(1, 1, 1)` has `Phi_1 = 3 != 0` under `d_0 g`. | **First-need `Terms`:** Explicit `C^0` vertex anchor (`CochainReport.anchor = a`), finite 2-complex with `d_1 * d_0 = 0` (`FiniteComplex`), and dual witness (`DualWitness` with `d_0^T y = 0`, `||y||_infty <= 1`). | Anchoring `f(0)` separates `x` from `y` on `Task::ValueAtZero`; primal repair + dual circulation (`<c, y> = Phi_1`) certify exact `Q^1` / `H^1` obstruction without continuum assumptions. |
| **W2. Local Overlap -> Presheaf Gluing (`DER-52`)** | Pairwise overlap compatibility on a 3-window cover (`contexts = {0, 1, 2, 3}`). | Glue local sections `LocalReportSection` into one global section without checking cyclic parity. | `three_window_frustrated_parity_obstruction` / `SheafGluingObstruction` (`presheaf.rs`): pairwise intersections agree while the 3-window cycle has zero global sections. | **First-need `Terms`:** Explicit `CoveringSieve` covering the entire carrier (`covered == carrier`), `solve_observer_descent`, and `d_1 * d_0 = 0` exactness check. | `solve_observer_descent` returns a unique `global_section` iff all overlaps agree; otherwise it emits a typed `SheafGluingObstruction` naming `(context_i, context_j, point, value_i, value_j)`. |
| **W3. Zero Defect -> `Layer8Fda` Authority Firewall** | `Phi_1 = 0`, `Gamma_2 = 0`, or untrusted `ExternalAuthorityGrant` / `fda_license_granted = true` wire flag. | Mint operational authorization from zero cochain defect or unverified grant metadata. | `Layer8Fda::evaluate_with_grant` (`coda/layer8_fda.rs`): even when `Phi_1 = 0` and `Gamma_2 = 0`, any supplied `ExternalAuthorityGrant` triggers `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` (`FirewallDecision::RouteRefused`), and `None` routes to `FirewallDecision::RouteClosedResidual`. | **First-need `Terms`:** Strict separation of evaluation (`Layer1Foc..Layer7Or`) from external authorization (`Layer8Fda`), with an explicit external verifier (`OPEN`). | Enforces the Authority Conservation Law (`AuthorityEffect::None` on math/checkers): zero defect never promotes internally to `PermitAuthorized`. |
| **W4. Candidate Metadata -> Source-Bound Replay & Form Boundary** | Regenerated IDs, counts, `request_sha256` wrappers, or indefinite symmetric forms. | Accept an altered `(x, y)` collision when superficial metadata is refreshed, or accept literal non-Toeplitz `diag(1, -1)` under the companion shift. | Regenerating wrapper hashes on collapsed `Report::Forgotten` `(hist_x, hist_y)` still collides on `ProtectedQuestion::HasDatum`; `reconstruction_certificate::check` accepts the Toeplitz form `[[0, 1], [1, 0]]` and rejects literal non-Toeplitz `diag(1, -1)` with `NotIsometric`. | **First-need `Terms`:** Length-delimited canonical byte binding (`TraceRecord::canonical_bytes` in `authority_gap.rs`), pinned `source_sha256()` in `genesis_report_runtime.rs`, and explicit nondegeneracy/symmetry check in `reconstruction_certificate.rs`. | `genesis_report_runtime::evaluate` re-runs the pinned model and returns `Decision::Collision` regardless of refreshed outer metadata, while `reconstruction_certificate.rs` preserves its exact indefinite-form boundary. |

### Unified Running Discriminating Example `(x, y)` at WDP

Carrying `(hist_x, hist_y)` from [`ANA-003-GEN`](../ANA-003-GEN/paper.md) into `code/rust/wdp/` (`engine_wdp`):
1. **Linear Transport (`question_preserving_encoding.rs`, `engine_cochains.rs`):** Map `(has_datum ↦ constant term c)` onto `C^0` carriers `x = [0, 0, 0]` (`f_x(t) = 0`) and `y = [1, 1, 1]` (`f_y(t) = 1`). Unanchored `C^1` differences coincide: `R(x) = R(y) = edges([0, 0, 0])`, while `Task::ValueAtZero` requires `A(x) = 0 != 1 = A(y)`.
2. **Anchor Repair & Presheaf Gluing (`presheaf.rs`, `DER-52`):** Supplying `CochainReport.anchor = f(0)` separates `x` (`0`) from `y` (`1`). Embedding the check across a 3-window cover isolates pairwise agreement from cyclic frustration via `solve_observer_descent` (`SheafGluingObstruction`).
3. **Authorization Firewall (`coda/pipeline.rs`, `coda/layer8_fda.rs`):** Evaluating `evaluate_coda_pipeline_with_grant` separates `Phi_1 = 0, Gamma_2 = 0` (`RouteClosedResidual`) from unverified grants (`RouteRefused` with `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`), issuing `AuthorityToken = None`.
4. **Source-Bound Replay (`authority_gap.rs`, `genesis_report_runtime.rs`):** Under collapsed `Report::Forgotten`, regenerating candidate IDs, counts, or outer request wrappers does not cure the fiber collision: `genesis_report_runtime::evaluate` returns `Decision::Collision` for `(hist_x, hist_y)`, whereas supplying a fact-preserving report column yields `Decision::Decoder`.

### Five-Field Claim Cards (`WDP-COSMOS-01` .. `WDP-COSMOS-03`)

#### `C^0` Anchor Separation & Unanchored `C^1` Collision (`WDP-COSMOS-01`)
- **Statement:** On `question_preserving_encoding`, `x = [0, 0, 0]` and `y = [1, 1, 1]` share identical unanchored `C^1` edge differences `edges([0, 0, 0])` while `Task::ValueAtZero` splits `A(x) = 0 != 1 = A(y)`. Supplying the `C^0` vertex anchor `f(0)` (`CochainReport.anchor`) restores separation.
- **Holds On (Terms):** Integer quadratics with coefficients in `[-2, 2]`, `Task { derivative, value_at_zero }`, `encode_cochain`, and direct semantic checker `check` (`question_preserving_encoding.rs`).
- **Extends / Discharges:** Instantiates `GEN-WDP-74` and `QPE-1`..`QPE-4` on the running `(x, y)` pair; does not claim a cochain efficiency advantage over direct checking.
- **Counterexamples / Excluded Scope:** Removing `anchor` leaves `[0, 0, 0]` and `[1, 1, 1]` indistinguishable on `edges`; bounds outside `[-2, 2]` refuse with `CandidateOutOfDomain` / `TaskOutOfDomain`.
- **Proof and Receipt Pointers:** [`code/rust/wdp/question_preserving_encoding.rs`](../../../../code/rust/wdp/question_preserving_encoding.rs), [`code/rust/wdp/engine_cochains.rs`](../../../../code/rust/wdp/engine_cochains.rs); [`GEN-WDP-74`](docs/04_roadmap_and_gaps/genesis_bridge_register.md).

countermodel: Unanchored edge vectors `encode_cochain(task, [0, 0, 0]).edges == encode_cochain(task, [1, 1, 1]).edges == [0, 0, 0]` collide despite opposite `value_at_zero` answers.
obstructs: Deciding `Task::ValueAtZero` from `C^1` edge differences alone without a `C^0` vertex anchor.

#### Presheaf Gluing (`DER-52`) & `Layer8Fda` Non-Promotion Firewall (`WDP-COSMOS-02`)
- **Statement:** `solve_observer_descent` constructs a unique global section iff all pairwise overlaps agree on a verified `CoveringSieve`, returning `SheafGluingObstruction` otherwise (`presheaf.rs`). Separately, `Layer8Fda::evaluate_with_grant` refuses every supplied `ExternalAuthorityGrant` (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`) and routes zero-defect ungranted instances to `FirewallDecision::RouteClosedResidual`.
- **Holds On (Terms):** Finite `CoveringSieve` (`covered == carrier`), `LocalReportSection`, exact `BigRational` defects `(Phi_1, Gamma_2)`, and `Layer8Fda` (`coda/layer8_fda.rs`).
- **Extends / Discharges:** Connects `DER-52` (`LocalCompatibility`) and `GEN-WDP-O05` to the Rust `engine_wdp` pipeline (`evaluate_coda_pipeline_with_grant`).
- **Counterexamples / Excluded Scope:** Three windows with pairwise agreement and cyclic parity frustration yield `is_compatible = false` (`SheafGluingObstruction`); `Phi_1 = 0, Gamma_2 = 0` with `fda_license_granted = true` still returns `token_issued = false`.
- **Proof and Receipt Pointers:** [`code/rust/wdp/presheaf.rs`](../../../../code/rust/wdp/presheaf.rs), [`code/rust/wdp/coda/layer8_fda.rs`](../../../../code/rust/wdp/coda/layer8_fda.rs), [`code/rust/wdp/coda/pipeline.rs`](../../../../code/rust/wdp/coda/pipeline.rs); [`LocalCompatibility.lean`](../../../../fm/lean/AnomalonCosmos/LocalCompatibility.lean) (`three_window_frustrated_parity_obstruction`).

countermodel: Zero cochain defect `(Phi_1 = 0, Gamma_2 = 0)` paired with an external grant payload returns `(RouteRefused, None)` with `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`, and without a grant returns `(RouteClosedResidual, None)`.
obstructs: Promoting internal zero-defect checks or untrusted wire strings into operational authorization.

#### Replay Collision Refusal & Indefinite Form Boundary (`WDP-COSMOS-03`)
- **Statement:** `genesis_report_runtime::evaluate` detects `Decision::Collision` on `(hist_x, hist_y)` under collapsed `Report::Forgotten` even if superficial metadata (IDs, counts, wrapper hashes) is regenerated, while `reconstruction_certificate::check` accepts Toeplitz nondegenerate symmetric indefinite forms such as the Witt/hyperbolic plane `[[0, 1], [1, 0]]` (`det = -1`, congruent to `diag(1, -1)`) and rejects literal non-Toeplitz `diag(1, -1)` with `Rejection::NotIsometric` under companion shift `T e_0 = e_1` as well as singular or asymmetric matrices (`reconstruction_certificate_guard.rs`, `4 passed`).
- **Holds On (Terms):** Pinned `source_sha256()`, `TraceRecord::canonical_bytes` length-delimited encoding (`authority_gap.rs`), `Request` schema (`genesis_report_runtime.rs`), and exact `BigRational` symmetric matrix `g` (`reconstruction_certificate.rs`).
- **Extends / Discharges:** Instantiates `GEN-WDP-03`, `GEN-WDP-05`, `GEN-WDP-06`, and `DER-9163` (`reconstruction_certificate.rs`).
- **Counterexamples / Excluded Scope:** Refreshed IDs/hashes do not repair `Report::Forgotten`; `reconstruction_certificate::check` accepts Toeplitz indefinite forms (`[[0, 1], [1, 0]]`, `[[1, 2], [2, 1]]`, `[[1, 5/3], [5/3, 1]]`, 3D `[[1, 2, -2], [2, 1, 2], [-2, 2, 1]]`) without requiring positive-definiteness, while companion transport rejects non-Toeplitz `diag(1, -1)`.
- **Proof and Receipt Pointers:** [`code/rust/wdp/genesis_report_runtime.rs`](../../../../code/rust/wdp/genesis_report_runtime.rs), [`code/rust/wdp/authority_gap.rs`](../../../../code/rust/wdp/authority_gap.rs), [`code/rust/reconstruction_certificate.rs`](../../../../code/rust/reconstruction_certificate.rs), [`code/rust/wdp/tests/reconstruction_certificate_guard.rs`](../../../../code/rust/wdp/tests/reconstruction_certificate_guard.rs).

countermodel: `(hist_x, hist_y)` with refreshed IDs/hashes yields `Decision::Collision` under `Report::Forgotten`; `[[0, 1], [1, 0]]` passes `reconstruction_certificate::check`, whereas literal non-Toeplitz `diag(1, -1)` rejects with `NotIsometric` and singular `diag(1, 0)` rejects as singular.
obstructs: Treating outer hash regeneration as semantic repair, asserting that literal non-Toeplitz `diag(1, -1)` passes companion-transport `check`, or misstating `reconstruction_certificate::check` as requiring positive-definiteness.

### Cosmos Disposition Summary at Termination (`ANA-004-WDP`)

| Earlier Result / Obligation | Status at WDP | Boundary Note |
| --- | --- | --- |
| `OWE-05` external semantic license (`<>`) | `OPEN` | WDP begins from declared carriers, cochains, and observation tables; does not derive them from raw `<>`. |
| `DER-04` (`MirrorNonIdentification`) | `QUALIFIED` | Compares two supplied models; external participant observation stays a separate premise (`GENESIS.md`). |
| `GEN-WDP-01..75` (`genesis_bridge_register.md`) | `PRESERVED` (at declared scope) | Each row retains its finite/conditional scope without automatic promotion to `O01..O05`. |
| `reconstruction_certificate.rs` (`DER-9163`) | `PRESERVED` | Toeplitz indefinite nondegenerate symmetric forms (`[[0, 1], [1, 0]]`, `det = -1`) are accepted while non-Toeplitz `diag(1, -1)` refuses (`NotIsometric`) and singular/asymmetric forms refuse. |
| `GEN-WDP-O01..O05` & `Layer8Fda` grant verifier | `OPEN` | Carrier floor (`O01`), full refinement (`O02`), dynamic coherence/higher fillers (`O03`), QM axioms (`O04`), and institutional grant verification (`O05`, `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`) remain `OPEN`. Cosmos reconstruction stops here at WDP. |

> **Manifest Note:** Within the standalone `ANA-004-WDP` release envelope, both `ANA-004-WDP/README.md` and `ANA-004-WDP/witnessed_difference_programme_claim_ledger.md` were updated for Cosmos integration, leaving deposit manifests (`SHA256SUMS` / `MANIFEST.sha256`) for explicit release-packaging updates if republished.
