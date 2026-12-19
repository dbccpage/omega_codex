# Claim Ledger · Open Obligation Dossier · OWE-05 Occurrence License (`PG-R-GAP`)

- **Folder Path**: `dag/derivations/owe_05_occurrence_license/`
- **Place in the Derivation**: Rung 1 open bridge obligation (`OWE-05`)
- **Canonical Reading Entry**: [`dag/derivations/owe_05_occurrence_license/README.md`](README.md)
- **Naming Rule**: Open-obligation dossier directory `owe_<id>_<subject_slug>/README.md` (for example, `owe_05_occurrence_license/README.md` for `OWE-05`), keeping the obligation statement, candidate terms, and discharge criteria in one canonical dossier. (concrete example: `campaign.md`)
- **Primary DAG Claims Covered**: 2 (one derived result and one open obligation)

## File inventory before the edge-without-nodes addition

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 4 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 4 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/owe_05_occurrence_license/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `OWE-05` · Pre-Genesis Diamond-to-Root Bridge Obligation

- **Code**: `PG-R-GAP-DIAMOND-TO-ROOT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `pg_r_gap_diamond_to_root_terms`
- **1. Statement and Terms (`holds_on`)**:
  OWED: In fm/lean/WitnessedDifference/BridgeObligationReductions.lean (DER-56), across all 16 binary relations rel2FromBits on a 2-endpoint carrier Bool, irreflexivity and off-diagonal inhabitedness hold iff rFF = false, rTT = false, and (rFT = true or rTF = true) (leaving only D2, D2rev, and S2Bool), with directed unmarked-to-marked root orientation (rTF = false) uniquely selecting D2 and symmetric apartness (rFT = rTF) uniquely selecting S2Bool (bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction). Conversely, on the supplied singleton comparison carrier Unit, no single binary relation rUU or indexed multi-channel family R : I -> Unit -> Unit -> Bool is simultaneously irreflexive and inhabited, every pure map f : Unit -> Bool collapses any irreflexive relation on Bool to false, and every observable difference channel obs i u1 != obs i u2 on Unit is false (indexed_unit_relation_and_profile_irrefl_obstruction), keeping the bipartite endpoint split S1 an explicit owed admission. This directed root-cut comparison belongs to the oriented route. The U0 floor in DER-800 uses a supplied free orbit. Directed normalization still requires selection. The mark is received at the presentation boundary. Receipt supplies no exterior object or authority. DER-9143 checks conditional denotation when the occurrence is supplied. The semantic license to supply the occurrence remains open.
  *Terms required*: `pg_r_gap_diamond_to_root_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-02` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Pre-Genesis diamond-to-root gap is priced explicitly by S1.*
  - `DER-56` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Exhaustive 16-relation Bool classification vs. single and multi-channel Unit irreflexivity obstructions isolate the bipartite endpoint split S1 for OWE-05.*
  - `DER-58` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *DER-58 formalizes constructive reductions and boundary certificates motivating OWE-05.*
  - `DER-9143` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The conditional interpretation accounts for the inscription without supplying its model from syntax.*
  - `DER-9148` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The receipt recognizes the mark and leaves the replay state unchanged. The association with a two-ended occurrence remains owed.*
  - `DER-9149` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Specifies a sufficient scoped report policy. Licensing the supply of an occurrence from the mark remains owed.*
  - `DER-9150` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Exposes the supplied data needed to operate on certified ends and to relate ends across sites.*
  - `DER-9155` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The receipt and carrier binding remain supplied.*
  - `DER-14100` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Candidate 4 confirms one-mark carriers and bounded unary rewrites do not split '<>' into two ends without borrowed two-ness.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`pg_r_gap_diamond_to_root_terms`) required to resolve it: OWED: In fm/lean/WitnessedDifference/BridgeObligationReductions.lean (DER-56), across all 16 binary relations rel2FromBits on a 2-endpoint carrier Bool, irreflexivity and off-diagonal inhabitedness hold iff rFF = false, rTT = false, and (rFT = true or rTF = true) (leaving only D2, D2rev, and S2Bool), with directed unmarked-to-marked root orientation (rTF = false) uniquely selecting D2 and symmetric apartness (rFT = rTF) uniquely selecting S2Bool (bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction). Conversely, on the supplied singleton comparison carrier Unit, no single binary relation rUU or indexed multi-channel family R : I -> Unit -> Unit -> Bool is simultaneously irreflexive and inhabited, every pure map f : Unit -> Bool collapses any irreflexive relation on Bool to false, and every observable difference channel obs i u1 != obs i u2 on Unit is false (indexed_unit_relation_and_profile_irrefl_obstruction), keeping the bipartite endpoint split S1 an explicit owed admission. This directed root-cut comparison belongs to the oriented route. The U0 floor in DER-800 uses a supplied free orbit. Directed normalization still requires selection. The mark is received at the presentation boundary. Receipt supplies no exterior object or authority. DER-9143 checks conditional denotation when the occurrence is supplied. The semantic license to supply the occurrence remains open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/01_pregenesis/foundation_notes/research_map.md`, `dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/1_admission_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`pg_r_gap_diamond_to_root_terms`) plus a source-bound verification receipt.


### DER-9167 · An edge without nodes

**Statement.** A supplied occurrence has two formal positions. Within-occurrence equality is invariant under exchange, and every locally distinct filling gives the same answers. Two disjoint edges on four occupants and a path on three agree on every such question. Only the path has a shared end. No predicate of the complete local answer table classifies touching in every locally distinct filling. An inhabited occurrence index also excludes a filling on the empty vertex type. OWE-05 remains open for the binding and coverage of a received mark.

**Holds On (Terms).** `S0_lean_core_host`, supplied by OWE-01.

**Discharges / Extends.** The construction uses DER-9140. Its comparison motivates OWE-05, which remains open.

**Counterexamples / Excluded Scope.** A path and two disjoint edges agree on the complete table of within-occurrence equality questions. They differ on the existence of a shared end.

**Lean / Rust / Receipt Pointers.** The registered Lean module has seven theorems, including `no_local_junction_classifier`. [Derivation](edge_without_nodes/README.md) · [Lean module](../../../lean4/WitnessedDifference/EdgeWithoutNodes.lean) · [Source-bound receipt](edge_without_nodes/lean.json)
