# Claim Ledger · Architecture Review & Clock/Checkpoint Obligations

- **Folder Path**: `dag/derivations/architecture_review/`
- **Place in the Derivation**: Cross-stage governance and clock/checkpoint review records (`OWE-3008`..`OWE-3438`)
- **Canonical Reading Entry**: [`dag/derivations/architecture_review/README.md`](README.md)
- **Naming Rule**: Descriptive snake_case dossier or register filename (for example, `architecture_foundations_review_2026-11-13.md` in `architecture_review`), with node-specific files following `der_<id>_<subject_slug>.md` and verification artifacts stored under `evidence/` or `receipts/`. (concrete example: `architecture_foundations_review_2026-11-13.md`)
- **Primary DAG Claims Covered**: 17 (`OWED`: 17; status details: `DISCHARGED_PROOF_OBLIGATION`: 6, `OPEN_PROOF_OBLIGATION`: 11)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 1 |
| `receipt` | 63 |
| `review` | 5 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 65 |
| `historical_intake` | 4 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/architecture_review/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `OWE-3280` · PFP isolated functional crate failed its pinned factory vector test (exit 101) while Anomalon (73) and TFQ …

- **Code**: `INTAKE-3280` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): PFP isolated functional crate failed its pinned factory vector test (exit 101) while Anomalon (73) and TFQ (71) passed. Read in dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md (sha256 685fce2befa7), L8264. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): PFP isolated functional crate failed its pinned factory vector test (exit 101) while Anomalon (73) and TFQ (71) passed. Read in dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md (sha256 685fce2befa7), L8264. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3281` · Quorum: Lean Quorum.lean printed axioms for partition, retention equivalence and quorum-three …

- **Code**: `INTAKE-3281` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Quorum: Lean Quorum.lean printed axioms for partition, retention equivalence and quorum-three counterexample; Rust 349,524 finite cases. Read in dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md (sha256 685fce2befa7), L8358. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Quorum: Lean Quorum.lean printed axioms for partition, retention equivalence and quorum-three counterexample; Rust 349,524 finite cases. Read in dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md (sha256 685fce2befa7), L8358. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3282` · PFP eight_clause_fidelity_does_not_certify_constant_detector cited as established

- **Code**: `INTAKE-3282` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16430` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16430. Recovered claim (medium value): PFP eight_clause_fidelity_does_not_certify_constant_detector cited as established Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), endpoints. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
  - `DER-16430` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16430` (`DER-16430` (`Reasoning.GuardedReadouts`: `constant_pass_detector_is_total`, `constant_pass_detector_not_adequate`, `eight_clause_fidelity_does_not_certify_constant_detector`, `finite_bool_fidelity_adequacy_separation`)). Retrieve `DER-16430` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16430. Recovered claim (medium value): PFP eight_clause_fidelity_does_not_certify_constant_detector cited as established Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), endpoints. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16430`
  - **Lean verification receipt**: `see discharging node(s) `DER-16430``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16430`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16430`. Retrieve `DER-16430` for its exact statement, terms, and evidence.

---

### `OWE-3283` · TFQ repo chsh_le_two_sqrt_two (Tsirelson bound) cited

- **Code**: `INTAKE-3283` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): TFQ repo chsh_le_two_sqrt_two (Tsirelson bound) cited Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), endpoints H2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): TFQ repo chsh_le_two_sqrt_two (Tsirelson bound) cited Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), endpoints H2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3284` · no_total_readout and authorization_requires_both cited from external repo

- **Code**: `INTAKE-3284` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): no_total_readout and authorization_requires_both cited from external repo Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), mechanisms. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): no_total_readout and authorization_requires_both cited from external repo Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), mechanisms. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3285` · External-repo supply_no_op and genesis_underivable (Inertia) cited as established; only a recovered copy …

- **Code**: `INTAKE-3285` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16822` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16822. Recovered claim (medium value): External-repo supply_no_op and genesis_underivable (Inertia) cited as established; only a recovered copy exists under dag/derivations, no node Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), spine/inventory. The reader could not decide whether a node carries it (lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/Inertia.lean; reason: Lean in recovered_sources not built; unclear if counts as mechanized). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
  - `DER-16822` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Every bare supply returns the same regime. In the empty genesis regime neither an instance nor an applicable rule supplies a derivation.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16822` (`DER-16822` (`Reasoning.GradeOneRetained`: `supply_no_op`, `genesis_underivable`)). Retrieve `DER-16822` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16822. Recovered claim (medium value): External-repo supply_no_op and genesis_underivable (Inertia) cited as established; only a recovered copy exists under dag/derivations, no node Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), spine/inventory. The reader could not decide whether a node carries it (lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/Inertia.lean; reason: Lean in recovered_sources not built; unclear if counts as mechanized). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16822`
  - **Lean verification receipt**: `see discharging node(s) `DER-16822``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16822`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md`, `dag/derivations/integration/grade_one_agent_1/paired/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16822`. Retrieve `DER-16822` for its exact statement, terms, and evidence.

---

### `OWE-3286` · Obstructed triangle L1 repair floor phi1 = gamma2 = 13/12

- **Code**: `INTAKE-3286` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16391` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16391. Recovered claim (medium value): Obstructed triangle L1 repair floor phi1 = gamma2 = 13/12 Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), M1 audit group A. A check exists (code/rust/tests/m1_starting_point_audit.rs:group_a_obstructed_triangle_13_12_and_independent_cochain_checks) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
  - `DER-16391` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16391` (`DER-16391` (`Reasoning.ExactFixtures`: `triangle_floor`, `triangle_floor_attained`)). Retrieve `DER-16391` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16391. Recovered claim (medium value): Obstructed triangle L1 repair floor phi1 = gamma2 = 13/12 Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), M1 audit group A. A check exists (code/rust/tests/m1_starting_point_audit.rs:group_a_obstructed_triangle_13_12_and_independent_cochain_checks) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16391`
  - **Lean verification receipt**: `see discharging node(s) `DER-16391``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16391`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16391`. Retrieve `DER-16391` for its exact statement, terms, and evidence.

---

### `OWE-3287` · Affine clock rate mismatch has residual 1 on two clocks (no common affine sync)

- **Code**: `INTAKE-3287` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Affine clock rate mismatch has residual 1 on two clocks (no common affine sync) Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), M1 audit group B. A check exists (code/rust/tests/m1_starting_point_audit.rs:group_b_affine_clock_rate_mismatch_and_retention_controls) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
  - `DER-16392` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Checks the additive offset obstruction and the independent rescaling that synchronizes these clocks.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Affine clock rate mismatch has residual 1 on two clocks (no common affine sync) Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), M1 audit group B. A check exists (code/rust/tests/m1_starting_point_audit.rs:group_b_affine_clock_rate_mismatch_and_retention_controls) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3288` · Elapsed worldline duration is path-dependent: no event potential reproduces it

- **Code**: `INTAKE-3288` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16393` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16393. Recovered claim (medium value): Elapsed worldline duration is path-dependent: no event potential reproduces it Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), M1 audit group B. A check exists (code/rust/tests/m1_starting_point_audit.rs:group_b_sync_potential_vs_elapsed_worldline_duration) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
  - `DER-16393` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16393` (`DER-16393` (`Reasoning.ExactFixtures`: `worldline_duration`)). Retrieve `DER-16393` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16393. Recovered claim (medium value): Elapsed worldline duration is path-dependent: no event potential reproduces it Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), M1 audit group B. A check exists (code/rust/tests/m1_starting_point_audit.rs:group_b_sync_potential_vs_elapsed_worldline_duration) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16393`
  - **Lean verification receipt**: `see discharging node(s) `DER-16393``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16393`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16393`. Retrieve `DER-16393` for its exact statement, terms, and evidence.

---

### `OWE-4188` · Execution log: ~90 bullet records of commands, tool versions, exit codes and counts for all checkpoints (e.g

- **Code**: `INTAKE-4188` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Execution log: ~90 bullet records of commands, tool versions, exit codes and counts for all checkpoints (e.g. 58 spine declarations rechecked, 806 Rust body comparisons, 524,288 schedules, 41,472 scene-selector comparisons, 349,524 quorum cases, 131,072 quorum transcript cases). Read in dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md (sha256 685fce2befa7), Execution record, L8140-8418. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Execution log: ~90 bullet records of commands, tool versions, exit codes and counts for all checkpoints (e.g. 58 spine declarations rechecked, 806 Rust body comparisons, 524,288 schedules, 41,472 scene-selector comparisons, 349,524 quorum cases, 131,072 quorum transcript cases). Read in dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md (sha256 685fce2befa7), Execution record, L8140-8418. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4189` · LGGR joint-kernel replay: 729 pairs of 2x2 D and 1x2 Q over {-1,0,1}; nonzero QD row has perpendicular …

- **Code**: `INTAKE-4189` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): LGGR joint-kernel replay: 729 pairs of 2x2 D and 1x2 Q over {-1,0,1}; nonzero QD row has perpendicular spanning vector in [-2,2] box, making direct search complete for those shapes. Read in dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md (sha256 685fce2befa7), L8298. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): LGGR joint-kernel replay: 729 pairs of 2x2 D and 1x2 Q over {-1,0,1}; nonzero QD row has perpendicular spanning vector in [-2,2] box, making direct search complete for those shapes. Read in dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md (sha256 685fce2befa7), L8298. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4190` · Sign-test arithmetic: 5/5 agreement p=1/32, 6/7 gives 1/16, 7/8 gives 9/256

- **Code**: `INTAKE-4190` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31730` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31730 (sign_tails). Recovered claim (low value): Sign-test arithmetic: 5/5 agreement p=1/32, 6/7 gives 1/16, 7/8 gives 9/256 Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), audit of earlier review. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
  - `DER-31730` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31730 (sign_tails).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31730` (`DER-31730` (`Reasoning.BudgetAndCountEvidence`: `total_budget`, `bounded_budget`, `indexed_steps`, `half_turn`)). Retrieve `DER-31730` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31730 (sign_tails). Recovered claim (low value): Sign-test arithmetic: 5/5 agreement p=1/32, 6/7 gives 1/16, 7/8 gives 9/256 Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), audit of earlier review. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31730`
  - **Lean verification receipt**: `see discharging node(s) `DER-31730``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31730`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31730`. Retrieve `DER-31730` for its exact statement, terms, and evidence.

---

### `OWE-4191` · LGGR verdict_ceiling_on_collision cited as established

- **Code**: `INTAKE-4191` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): LGGR verdict_ceiling_on_collision cited as established Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), endpoints. The reader could not decide whether a node carries it (reason: External repo theorem; only mentioned in FiberMinimaxAcceptor comments in lean4). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): LGGR verdict_ceiling_on_collision cited as established Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), endpoints. The reader could not decide whether a node carries it (reason: External repo theorem; only mentioned in FiberMinimaxAcceptor comments in lean4). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4192` · Atlas-archive collision_obstructs_factor cited

- **Code**: `INTAKE-4192` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Atlas-archive collision_obstructs_factor cited Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), spine. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Atlas-archive collision_obstructs_factor cited Read in dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md (sha256 3cc2e5ab4a50), spine. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4193` · Q has no square root of 3 (so rational boosts need Pythagorean pairs)

- **Code**: `INTAKE-4193` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-32067` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-32067 (dvd_of_square, sqrt_three). Recovered claim (low value): Q has no square root of 3 (so rational boosts need Pythagorean pairs) Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), Lorentz section. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0617` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0617.*
  - `DER-32067` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-32067 (dvd_of_square, sqrt_three).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32067` (`DER-32067` (`Reasoning.FiniteImageAndRoots`: `image_mem`, `image_bound`, `full_image`, `defect_zero`)). Retrieve `DER-32067` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-32067 (dvd_of_square, sqrt_three). Recovered claim (low value): Q has no square root of 3 (so rational boosts need Pythagorean pairs) Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), Lorentz section. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-32067`
  - **Lean verification receipt**: `see discharging node(s) `DER-32067``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-32067`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32067`. Retrieve `DER-32067` for its exact statement, terms, and evidence.

---

### `OWE-4194` · r10 affine counterexample with residual 1

- **Code**: `INTAKE-4194` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): r10 affine counterexample with residual 1 Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), M1 section. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): r10 affine counterexample with residual 1 Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), M1 section. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4195` · Minimal obstructed simple comparison graph has 3 clocks

- **Code**: `INTAKE-4195` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Minimal obstructed simple comparison graph has 3 clocks Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), sync section. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Minimal obstructed simple comparison graph has 3 clocks Read in dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md (sha256 ff3486c0d159), sync section. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/architecture_review/2026-11-13/u0_to_clock_starting_point.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.
