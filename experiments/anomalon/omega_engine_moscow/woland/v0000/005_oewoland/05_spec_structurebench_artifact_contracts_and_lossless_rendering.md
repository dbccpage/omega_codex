# StructureBench Artifact Contracts, Relational Validation & Lossless Novella Rendering Specification

**Bounded Context:** `omega_engine_woland`  
**Location:** `omega_engine_education/documentation/woland_swarm/05_spec_structurebench_artifact_contracts_and_lossless_rendering.md`  
**Status:** Canonical Design Specification  
**Governing Councils:** `L3_logos_techne` (Code & Architecture), `L3_logos_thanatos` (Adversarial Truth)  
**AuthorityEffect:** `None`  
**Literature Anchor:** StructureBench (2025), RFC 8785 Canonical JSON, Clean Architecture Invariants  

> **Implementation status:** RFC 8785 is a design target, not a verified
> property of the current Python serializers. The implementation presently
> guarantees the narrower sorted-key UTF-8 JSON profile stated in `PROJECT.md`.

---

## 1. Executive Summary & The 4-Artifact Invariant

Every executed bout of the **Woland Swarm** must emit exactly four canonical output files into an isolated, task-keyed run directory under `_intelligence/_woland/runs/<task_key>/`:

```text
+---------------------------------------------------------------------------------------------------------+
|                                    THE 4 CANONICAL OUTPUT ARTIFACTS                                     |
|                                                                                                         |
|  1. receipt.json         ---> Sorted-key UTF-8 JSON metadata, timings, and cryptographic hashes          |
|  2. novella.md           ---> Lossless CommonMark dramatic transcript of all 7 Acts without truncation  |
|  3. dda_actions.jsonl    ---> Discrete Deformation Algebra step-by-step state transition stream         |
|  4. summary.json         ---> Terminal observables, defect norms (Phi_1, Gamma_2), and witness verdict  |
+---------------------------------------------------------------------------------------------------------+
```

---

## 2. StructureBench Relational Constraint Validation

To prevent LLM hallucination in multi-file outputs, the Woland Swarm applies **StructureBench Relational Invariants** across the emitted files:

### 2.1 Unary Schema Invariants ($C_1$)

- `receipt.json` must validate strictly against `WolandBoutReceiptV1` Pydantic v2 schema.
- `summary.json` must validate strictly against `WolandBoutSummaryV1` schema.
- All JSON keys must be sorted deterministically in ordinal UTF-8 byte order.
- Encoding must be pure UTF-8 with zero byte-order mark (`\xef\xbb\xbf`).

### 2.2 Binary Cross-File Referential Invariants ($C_2$)

- **Receipt-Summary Bijection:** The `task_key`, `receipt_id`, and `selected_candidate_id` in `receipt.json` must match `summary.json` byte-for-byte.
- **Novella-Action Step Bijection:** Every action recorded in `dda_actions.jsonl` with timestamp $t$ must correspond to an explicit scene turn in `novella.md`.
- **Cryptographic Hash Binding:** `receipt.json` must record the exact SHA256 digests of `novella.md`, `dda_actions.jsonl`, and `summary.json`.

### 2.3 Triplet Context-Dependent Invariants ($C_3$)

- If `summary.json` declares `terminal_verdict == "PASS_TO_MASTER"`, then:
  1. `novella.md` must contain an untruncated Act VII scene with The Master's Lean 4 proof term.
  2. `dda_actions.jsonl` must end with a state transition exhibiting $\Phi_1 = 0$ and $\Gamma_2 = 0$.
  3. `receipt.json` must contain a non-empty `lean4_proof_hash`.

---

## 3. Lossless Novella Rendering Engine

The `novella.md` document is not an ephemeral chat transcript; it is a permanent literary and mathematical record of the reasoning trajectory:

### 3.1 Structural Act Sections

The markdown document must render all 7 Acts under standardized headers:

- `# Act I: Patriarchs' Ponds — The Cold Pre-filter`
- `# Act II: The Griboedov Restaurant — Cache & Compute Allocation`
- `# Act III: Dr. Stravinsky's Clinic — Loop Quarantine`
- `# Act IV: The Variety Theatre — Adversarial Dialectic Performance`
- `# Act V: Apartment No. 50 — The 9-Dot Gauge Break`
- `# Act VI: The Great Ball at Satan's — Truth Firewall & Claim Hygiene`
- `# Act VII: Satan's Gate — Terminal Adjudication & The Manuscripts`

### 3.2 Anti-Truncation & Zero-Data-Loss Law

- Character dialogues, mathematical derivations, code diffs, and intermediate errors are rendered in full.
- No `... [truncated] ...` or `[rest of output omitted]` placeholders are permitted.

---

## 4. Summary & Claim Hygiene Ledger

```text
====================================================================================================
CLAIM HYGIENE LEDGER: WOLAND STRUCTUREBENCH ARTIFACT SPECIFICATION
====================================================================================================
1. What this specification supports:
   - Strict 4-file emitted artifact contracts with relational schema validation.
   - Cross-file cryptographic hash binding and exact-type verification.
   - Lossless CommonMark rendering of all 7 dialectical acts.

2. What this specification does NOT support:
   - Claims that structural adherence alone guarantees semantic soundness without external verifier gates.

3. Narrowest Defensible Claim:
   - StructureBench relational validation eliminates cross-file inconsistencies, dangling references, 
     and truncated outputs across multi-agent bout executions.
====================================================================================================
```
