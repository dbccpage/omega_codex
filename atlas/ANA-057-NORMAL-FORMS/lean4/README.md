# ANA-057-NORMAL-FORMS — Temporary Lean 4 Testing & Staging Ground

**AuthorityEffect:** None. `certified_implies_authorized: false`.

This directory is a **temporary testing and staging ground only**. It is **not** a canonical Lean home and is **not** registered as a production Lake library in `fm/lean/lakefile.toml`.

## Single Canonical Lean Home

- **Canonical Lean root:** [`fm/lean/NormalForms/`](../../../fm/lean/NormalForms/README.md)
- **Lake target:** `NormalForms` in [`fm/lean/lakefile.toml`](../../../fm/lean/lakefile.toml)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0` (`fm/lean/lean-toolchain`)
- **Build command (run from `fm/lean`):** `lake build NormalForms`

## Staged Files

| File | Origin | Status | Notes |
| --- | --- | --- | --- |
| `AlephIR.lean` | `atlas/ANA-053-SYMBOLGAME/lean/normal_forms/AlephIR.lean` | Promoted (frozen historical staging provenance) | Promoted to canonical [`fm/lean/NormalForms/AlephIR.lean`](../../../fm/lean/NormalForms/AlephIR.lean) (`NF-16`, `import Init`, `#print axioms` recorded on all 17 public theorems, zero `Classical.choice`). Retained here only as historical provenance. |
| `NormalForms.lean` | `atlas/ANA-053-SYMBOLGAME/lean/normal_forms/NormalForms.lean` | Partially promoted (Sections 1, 3, and 4 → `RelationalDecompositions.lean` as `NF-07`; Section 5 Codd/Zaniolo 3NF & EKNF → `ClassicalThreeNf.lean` as `NF-37`) | Remaining monolithic sections containing `-- DRAFT | ` placeholders (4NF/ETNF/RFNF/SKNF/5NF/DKNF/NF2) remain staged pending refactoring and proof completion. |
| `SimplexNf.lean`, `SimplexNf/{Axioms,BqnfSlice,ExternalBqnf}.lean`, `lakefile.toml` | `atlas/ANA-057-NORMAL-FORMS/docs/normal_forms/000_normal_forms/lean4/` | Staged scratch replay | Older namespace copies (`Atlas.Bqnf`, `ResearchPrograms.NormalForms.BQNF`) retained for scratch comparison against canonical `SnfRetirement.{BqnfSlice,ExternalBqnf}`. |

Ten duplicate files previously in `docs/normal_forms/000_normal_forms/lean4/` (`BqnfSignPacket.lean`, `FiniteNormalFormObligations.lean`, `NormalFormLaws.lean`, `NormalFormsCore.lean`, `SwitchingNormalForm.lean`, and `SnfRetirement/{BqnfSlice,ExternalBqnf,PassageAndFaceContracts,SixNf,SixNfDomains}.lean`) were removed because their canonical owners reside in `fm/lean/NormalForms/`.

## Promotion Gate to `fm/lean/NormalForms/`

Before moving any declaration from this directory into `fm/lean/NormalForms/`, verify:

1. Zero `sorry`, zero `admit`, zero `-- DRAFT |` commented placeholders, zero custom `axiom`, and zero `native_decide`.
2. Clean elaboration under `fm/lean/lean-toolchain` (`leanprover/lean4:v4.35.0`) via `lake build NormalForms`.
3. Explicit `#print axioms` audit recorded in `atlas/ANA-057-NORMAL-FORMS/paper_lean_reference_map.yaml`.
4. Matching claim row in `atlas/ANA-057-NORMAL-FORMS/paper_claim_ledger.md` with explicit scope fence.
5. Delete or retire the promoted staging copy so canonical ownership remains single-homed in `fm/lean/NormalForms/`.
