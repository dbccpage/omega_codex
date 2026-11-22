# Claim Ledger · Open Obligation Dossier · OWE-10601 Scalar Walk Terms

- **Folder Path**: `dag/derivations/owe_10601_scalar_walk_terms/`
- **Place in the Derivation**: Rung 7 Milestone 6 open terms dossier (`OWE-10601`)
- **Canonical Reading Entry**: [`dag/derivations/owe_10601_scalar_walk_terms/README.md`](README.md)
- **Naming Rule**: Open-obligation dossier directory `owe_<id>_<subject_slug>/README.md` (for example, `owe_10601_scalar_walk_terms/README.md` for `OWE-10601`), keeping the obligation statement, candidate terms, and discharge criteria in one canonical dossier. (concrete example: `README.md`)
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

Every claim assigned primarily to `dag/derivations/owe_10601_scalar_walk_terms/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `OWE-10601` · Terms of the scalar walk: one Gaussian-rational amplitude per site of Z/p, a translation-invariant nearest-neighbour update, the norm re^2 + im^2 and graph distance |j| are declared

- **Code**: `DECLARED-SCALAR-WALK-TERMS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: Priced as NEEDED by DER-14702 (WitnessedDifference.ScalarWalkStepCohomology): every 1-component norm-preserving nearest-neighbour walk on Z/p (p >= 5) induces a deterministic shift graph detShiftGraph of p isolated chains with Stage 5 cycle rank b1 = 0 and trivial H1Class (detShiftGraph_all_h1_zero), whereas the 2-component Pythagorean spinor walk on Int -> G x G satisfies two-sided operator unitarity, mixes nontrivially onto two sites, and induces nonzero diamond H1Class interference holonomy (spinorDiamond_nonzero_h1), retiring declared_scalar_walk_terms as NEEDED DER-14702. DER-12602 holds on this declared 1-component architecture: one amplitude per site in the Gaussian rationals, sites Z read through p-periodic data, the update (U f)(x) = a f(x-1) + b f(x) + c f(x+1) with its adjoint, the squared norm re^2 + im^2, and graph distance |j| wrapping round Z/p. Owed: a reason, from earlier nodes, deriving this carrier, update, squared norm, and graph distance rather than supplying them as declared architecture.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
- **3. Argument, Construction, or Counterexample**:
  Recorded as an open or priced obligation (`OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target and the terms (`S0_lean_core_host`) required to discharge it: OWED: Priced as NEEDED by DER-14702 (WitnessedDifference.ScalarWalkStepCohomology): every 1-component norm-preserving nearest-neighbour walk on Z/p (p >= 5) induces a deterministic shift graph detShiftGraph of p isolated chains with Stage 5 cycle rank b1 = 0 and trivial H1Class (detShiftGraph_all_h1_zero), whereas the 2-component Pythagorean spinor walk on Int -> G x G satisfies two-sided operator unitarity, mixes nontrivially onto two sites, and induces nonzero diamond H1Class interference holonomy (spinorDiamond_nonzero_h1), retiring declared_scalar_walk_terms as NEEDED DER-14702. DER-12602 holds on this declared 1-component architecture: one amplitude per site in the Gaussian rationals, sites Z read through p-periodic data, the update (U f)(x) = a f(x-1) + b f(x) + c f(x+1) with its adjoint, the squared norm re^2 + im^2, and graph distance |j| wrapping round Z/p. Owed: a reason, from earlier nodes, deriving this carrier, update, squared norm, and graph distance rather than supplying them as declared architecture.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/scalar_walk_no_mixing/README.md`, `dag/derivations/08_spine/der_14700_relativity_stage7.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: OPEN_PROOF_OBLIGATION`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.
