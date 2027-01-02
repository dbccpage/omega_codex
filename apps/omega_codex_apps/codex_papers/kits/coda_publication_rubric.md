# CODA Research Program & Paper Publication Rubric

**Canonical Specification:** `coda_publication_rubric.md`  
**AuthorityEffect:** None  
**Governing Skill:** `/lib-coda-librarian`  
**Compliance Standard:** Paper Release Preflight & GTOC/GTLA Rigor Standard  

---

## 1. Research Program Naming & Prefixing Convention

A **Research Program** is a top-level dictionary container of research papers located directly under `omega_engine/research/published/`.

### Directory Naming Syntax

$$\texttt{NNN\_<lowercase\_slug>}$$

- **Prefix:** Exactly three decimal digits `NNN` in the range `000` to `899` (e.g., `001`, `004`, `008`).
- **Separator:** **One and only one underscore (`_`)**. Hyphens or multiple underscores immediately following the digits are strictly forbidden.
- **Slug:** Lowercase alphanumeric words separated by single underscores (e.g., `001_coda`, `003_quantum_foundations`, `004_projection_obstruction`, `008_engine_runtime`).

---

## 2. Research Paper Trio/Quartet Structure & Per-Paper Folder Layout

Each Research Paper is a container of sections and MUST exist within its own dedicated folder (`omega_engine/research/published/NNN_<programme_slug>/<paper_slug>/`):

1. **Main Monograph Paper:** `<paper_slug>.md`
   - Contains the core prose, mathematical foundations, theorems, worked examples, and section structure.
   - MUST NOT contain an embedded change log or claim ledger table.
2. **Change Log File:** `<paper_slug>_change_log.md`
   - Contains the complete dated version history, additions, edits, and supersession notes.
3. **Claim Ledger File:** `<paper_slug>_claim_ledger.md`
   - Contains the authoritative claim table (`Claim ID`, `Type`, `Statement`, `Status`, `Locus`).
4. **Math Spine File (Optional 4th File):** `<paper_slug>_math_spine.md`
   - Optional container for extensive, multi-page prose proofs when detailed proofs exceed 500 lines or would clutter the main paper prose. Short proofs remain inline in the main paper.
5. **Support Documents Sub-folder (`docs/`):**
   - Contains `descriptions.md` (MUST conform to single-version Unicode Word-document standard defined in `coda_atlas/_kits/descriptions_specification.md`), `keywords.md`, `provenance.md`, `update_packet.md`, and `SHA256SUMS`.
6. **Executable Python Proof Sub-folder (`code/`):**
   - Contains executable Python property tests (`<claim_id>_test.py` or `<paper_slug>_replay.py`) for any proofs that must be mechanized.

### The Python $\leftrightarrow$ Lean 4 $\leftrightarrow$ Prose Proof Triad Tie-Out (Anti-LLM-Slop Law)

- **Small Fragment Verification:** Before adding a claim or proof to the monograph body, test small code fragments in Python (`code/`) and Lean 4 (`omega_engine/lean4/research_programs/NNN_<slug>/<PaperSlug>.lean`).
- **Proof Triad Match:** Every mechanized theorem/lemma MUST have matching Python property tests, formal Lean 4 obligations, and prose proof documentation. Unverified prose-only handwaving or premature guesses are strictly forbidden.

---

## 3. Mandatory Identical Paper Skeleton Structure

Every paper in every Research Program MUST adhere strictly to the following invariant frontmatter and section skeleton (detailed in `coda_atlas/_kits/paper_frontmatter_specification.md`):

```markdown
<div align="center"># [Full Monograph Title]</div>
<div align="center">[Subtitle, only when the manuscript has one]</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">YYYY-MM-DD</div>
<div align="center">Version 1.0.0</div>

## Abstract

[Abstract Text]

**Why a researcher should care.** [Impact Summary]

---

## 1. Introduction & Related Work

## 2. Mathematical Foundation & Primitive Differences

## 3. Core Theorems & Structural Results

## 4. Worked Example & Falsifiability

## 5. Code / Lean4 Mechanization & Verification

## 6. Discussion & Non-Claims

---

## References

[1] ...

---

<!-- claim-id-body-index:begin -->
## Claim-ID body index (packaging)

| ID | Home |
|---|---|
| `C1` | sibling `NNN_slug_claim_ledger.md` |
<!-- claim-id-body-index:end -->
```text

---

## 4. Section Definitions & Claim Breakdown Types

### Section Categories
1. `FRONTMATTER`: Metadata block, Primitives Table, Core Topology, Refusal Box.
2. `ABSTRACT`: Abstract & Why a researcher should care.
3. `INTRODUCTION`: Section 1 (Context, motivation, related work).
4. `PRIMITIVES_AND_FOUNDATIONS`: Section 2 (Posets, cochains, primitive differences).
5. `CORE_THEOREMS`: Section 3 (Formal statements, prose proofs, structural bounds).
6. `WORKED_EXAMPLE`: Section 4 (Concrete numerical/symbolic instance, falsifiability).
7. `MECHANIZATION_AND_VERIFICATION`: Section 5 (Python/Rust/Lean4 verification).
8. `DISCUSSION_NON_CLAIMS`: Section 6 (Scope limits, non-claims, future work).
9. `REFERENCES`: Bibliography and Zenodo DOI links.
10. `CLAIM_INDEX`: Claim-ID body index pointing to sibling ledger.

### Claim Breakdown Types
Every claim registered in `{stem}_claim_ledger.md` MUST be assigned one of the 7 canonical types:

| Claim Type | Code | Description |
|---|---|---|
| **Lean 4 Proof Target** | `LEAN4_PROOF` | Formalized theorem/lemma in `omega_engine/lean4/research_programs/`. |
| **Prose Proof** | `PROSE_PROOF` | Mathematical proof in markdown (inline or in `{stem}_math_spine.md`). |
| **Python Code Demo** | `CODE_DEMO_PYTHON` | Executable Python verification script or Pydantic model. |
| **Rust Code Demo** | `CODE_DEMO_RUST` | Executable Rust unit or integration test in `omega_engine/crates/`. |
| **JS/TS Code Demo** | `CODE_DEMO_JS_TS` | Executable JavaScript / TypeScript / React UI component. |
| **Worked Example** | `WORKED_EXAMPLE` | Step-by-step concrete numerical or symbolic worked calculation. |
| **Theorem Definition** | `THEOREM_DEFINITION` | Formal definition, axiom, or structural theorem statement. |

---

## 5. CODA Librarian Audit & Governance Rules

The `/lib-coda-librarian` skill enforces the following automated compliance checks across all Research Programs:

1. **Folder Prefix Check:** Verify program folder matches `^\d{3}_[a-z0-9_]+$`.
2. **File Quartet Check:** Ensure main paper has separate `{stem}_change_log.md` and `{stem}_claim_ledger.md` files.
3. **No Inlined Change Log / Claim Ledger:** Reject any main paper that embeds raw change log or claim ledger tables internally.
4. **Skeleton Conformance:** Confirm all 13 mandatory skeleton sections exist in exact order.
5. **Claim-ID Bijection:** Run `python omega_engine_py/tools/claim_id_bijection.py` to verify every claim in the paper body appears in `{stem}_claim_ledger.md`.
6. **Global Index Sync:** Ensure all claims and paper paths are indexed in `omega_engine/research/_indexes/master_index.yaml`.
7. **Paper Release Preflight:** Pass all `/paper-release` gates (no leftover tags, valid references, clean YAML quotes, CC-BY-4.0 license, AuthorityEffect None).
