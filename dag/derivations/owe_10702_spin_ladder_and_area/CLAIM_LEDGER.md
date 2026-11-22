# Claim Ledger · Open Obligation Dossier · OWE-10702 Spin Ladder & Area Gap

- **Folder Path**: `dag/derivations/owe_10702_spin_ladder_and_area/`
- **Place in the Derivation**: Rung 7 Milestone 7 gravity open obligation dossier (`OWE-10702`)
- **Canonical Reading Entry**: [`dag/derivations/owe_10702_spin_ladder_and_area/README.md`](README.md)
- **Naming Rule**: Open-obligation dossier directory `owe_<id>_<subject_slug>/README.md` (for example, `owe_10702_spin_ladder_and_area/README.md` for `OWE-10702`), keeping the obligation statement, candidate terms, and discharge criteria in one canonical dossier. (concrete example: `README.md`)
- **Primary DAG Claims Covered**: 1 (`OWED`: 1; status details: `OPEN_PROOF_OBLIGATION`: 1)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 1 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 1 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/owe_10702_spin_ladder_and_area/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `OWE-10702` · Spin ladder terms: weights -j..j with squared raising coefficient (j - m)(j + m + 1), and the area reading of the Casimir

- **Code**: `SU2-LADDER-TERMS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: DER-12701 takes the spin-j ladder and its squared raising coefficients (j - m)(j + m + 1) as terms, and does not claim that the Casimir is an area. Owed: (a) recover the coefficients from a declared finite carrier, for example the symmetric power of a two-state carrier with its exchange, rather than supply them; (b) state what, in the Codex's terms, makes the square root of the Casimir an area of a surface pierced by an edge. The factor 8 pi gamma l_P^2 belongs to OWE-10704.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10702 is booked against the constructive host receipt of OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`S0_lean_core_host`) required to discharge it: OWED: DER-12701 takes the spin-j ladder and its squared raising coefficients (j - m)(j + m + 1) as terms, and does not claim that the Casimir is an area. Owed: (a) recover the coefficients from a declared finite carrier, for example the symmetric power of a two-state carrier with its exchange, rather than supply them; (b) state what, in the Codex's terms, makes the square root of the Casimir an area of a surface pierced by an edge. The factor 8 pi gamma l_P^2 belongs to OWE-10704.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12701_area_spectrum_ladder.md`, `dag/derivations/03_finite_obstruction/gravity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.
