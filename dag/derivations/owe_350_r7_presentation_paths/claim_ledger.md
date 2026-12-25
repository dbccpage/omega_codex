# Claim Ledger · Open Obligation Dossier · OWE-350 Rung 7 Presentation Paths & Cubical Agda XOR

- **Folder Path**: `dag/derivations/owe_350_r7_presentation_paths/`
- **Place in the Derivation**: Rung 7 presentation paths obligation dossier (`OWE-350`)
- **Canonical Reading Entry**: [`dag/derivations/owe_350_r7_presentation_paths/README.md`](README.md)
- **Naming Rule**: Open-obligation dossier directory `owe_<id>_<subject_slug>/README.md` (for example, `README.md` for `OWE-350`), keeping the obligation statement, candidate terms, and discharge criteria in one canonical dossier. (concrete example: `campaign.md`)
- **Primary DAG Claims Covered**: 1 (`OWED`: 1; status details: `OPEN_PROOF_OBLIGATION`: 1)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 4 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 3 |
| `historical_intake` | 1 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/owe_350_r7_presentation_paths/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `OWE-350` · Untruncated Univalence for Finite Presentations in a Host with Univalent Identity Types, and Whether It Arises from the Codex Itself

- **Code**: `SPINE-R6-UNTRUNCATED-UNIVALENCE-UNIVALENT-HOST` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `univalent_identity_host_terms`
- **1. Statement and Terms (`holds_on`)**:
  Partially discharged. DER-14302 prices the built-in Lean equality obstruction and supplies witnessed groupoid paths. In safe Cubical Agda, ObserverIdentity establishes (P ≡ Q) ≃ ExplicitPresIso P Q for varying set-valued carriers and readouts, with explicit inverses, all preservation fields, unit and inverse laws, associativity and distinct XOR loops. Checked with Agda 2.8.0.1-001a4ed and Cubical v0.9. Whether the R7 syntax and checker themselves yield this identification remains open.
  *Terms required*: `univalent_identity_host_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-701` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the truncated form is stated in Lean; the untruncated form needs univalent identity types, which Lean does not have.*
  - `DER-14302` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Establishes untruncated WPath univalence at zero extra host terms and HostEqUnivalentAt A A <-> IsSetPres A, retiring univalent_identity_host_terms as NEEDED DER-14302 specifically for host-Eq univalence.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`univalent_identity_host_terms`) required to resolve it: Partially discharged. DER-14302 prices the built-in Lean equality obstruction and supplies witnessed groupoid paths. In safe Cubical Agda, ObserverIdentity establishes (P ≡ Q) ≃ ExplicitPresIso P Q for varying set-valued carriers and readouts, with explicit inverses, all preservation fields, unit and inverse laws, associativity and distinct XOR loops. Checked with Agda 2.8.0.1-001a4ed and Cubical v0.9. Whether the R7 syntax and checker themselves yield this identification remains open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_finite_to_continuum/cubical_agda_track.md`, `dag/derivations/08_spine/der_14300_witnessed_identity_stage3.md`, `dag/derivations/owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md`, `fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean`, `fm/lean/Math/WitnessedDifference/ObserverIdentity.lean`
  - **Reconstruction note (2026-12-25)**: the Cubical Agda check cited in the statement above (`fm/agda/ObserverIdentity.agda`, Agda 2.8.0.1-001a4ed / Cubical v0.9) was retired and its content reconstructed in Lean; `fm/agda` is deleted. The statement text is unchanged (it is pinned by the node's `statement_sha256`); its Agda sentence is now a historical claim about a retired check. The per-declaration mapping, evidence classes, and the priced gap that remains are recorded in `agda_lean_reconstruction_ledger.md` in this folder, with axiom receipts in `agda_lean_reconstruction_axioms.txt`. OWE-350 remains open on the R7 question, exactly as before.
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`univalent_identity_host_terms`) plus a source-bound verification receipt.
