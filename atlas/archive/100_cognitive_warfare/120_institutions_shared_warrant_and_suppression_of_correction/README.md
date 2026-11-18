# Paper 011: Institutions, Shared Warrant, and the Suppression of Correction

- **Status:** Active companion paper (draft 0.1, 2026-11-15)
- **Companion Scope:** Companion extension to **sealed** [Paper 002: Institutions That Can Know](../030_institutions_that_can_know/README.md) (§§6.2–6.5 Anomalon Councils & `AuthorityEffect: None`) and cross-check against [witnessed_decisions/institution_checker.py](../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/institution_checker.py) and [documentation/programme/institution.md](../../../documentation/programme/institution.md). Sealed Paper `002` itself remains untouched.
- **Companions:** [Paper 009](../100_compressed_assertions_and_epistemic_integrity/README.md) (symmetric assertion audit), [Paper 010](../110_situated_inquiry_coupling_feedback_and_retained_distinctions/README.md) (situated coupling & feedback), [Papers 009–011 index](../papers_009_011.md).
- **Edition 0.2:** [Suppression of correction](editions/0.2/README.md). The draft 0.1 statements on this page are unchanged.

---

## 1. Overview & Symmetry Across Institutional Forms (`A0`, `A1`, `A4`)

An institution—whether secular committee, peer-review board, canonical tradition, or religious hierarchy—acts structurally through shared memory, ancestry of testimony, aggregation stages, admission burdens, and dissent retention. Using identical structural operators, the same epistemic failure modes and repair mechanisms appear regardless of whether an institution carries a secular or religious label.

The Lean 4 module [InstitutionalCorrection.lean](lean/InstitutionalCorrection.lean) (`9` theorems, zero `sorry`, verified under Lean `v4.35.0`; axiom census archived in [institutional_correction_axioms.txt](receipts/institutional_correction_axioms.txt)) and Python test harness [institutional_correction_check.py](code/institutional_correction_check.py) (output archived in [institutional_correction_receipt.json](receipts/institutional_correction_receipt.json)) establish the following finite structural results:

| Mechanism | Lean Theorem in [InstitutionalCorrection.lean](lean/InstitutionalCorrection.lean) | Axiom Profile | Finite Witness in [institutional_correction_receipt.json](receipts/institutional_correction_receipt.json) |
| --- | --- | --- | --- |
| **Shared ancestry invariance** | `shared_ancestry_same_kernel`, `duplicated_witnesses_cannot_resolve_split_fiber` | `[propext]` | `cloned_ensemble`: `raw_voice_count = 5`, `effective_lineage_count = 1` (`['anc_A']`); vs. `independent_ensemble`: `3` voices, `3` roots (`['anc_0', 'anc_1', 'anc_2']`) |
| **Zero-disagreement false consensus** | `zero_internal_disagreement_with_all_wrong`, `external_probe_breaks_false_consensus` | `[propext]` | Both `secular_committee` and `canonical_tradition` (`4` raw members, `internal_disagreements = 0`) emit `final_wrong = true` (`false_consensus_undetected`) at `probe_budget = 0`, and flip to `final_wrong = false` (`false_consensus_broken_by_probe`) at `probe_budget = 1` or `2` |
| **Composed local soundness failing globally & joint recovery** | `local_stages_sound_yet_composed_fails_global`, `joint_refinement_recovers_global` | `[propext]` | `stage_a_locally_valid: true` (preserving `localTargetA` parity), `stage_b_locally_valid: true`, yet composed map collapses `0` and `2` to `"even"` (`global_collision_present: true`, pair `[0, 2]`), while coupling `high_bit_obs` yields `joint_refinement_recovers_global: true` |
| **Asymmetric review burdens & dissent retention** | `asymmetric_burden_blocks_matched_challenge`, `suppression_prevents_reopen`, `retained_dissent_enables_reopen` | `[propext]` / `[propext, Quot.sound]` | Across both `secular_board` and `ritual_or_religious_hierarchy`: `council_symmetric_retained` (`2` vs. `2`) admits challenges `[2, 3, 4, 5, 6]`; raising challenger burden to `5` blocks `[2, 3, 4]`, leaving `reopen_preserved = []` when dissent is discarded vs. preserving `[2, 3, 4, 5, 6]` when dissent is retained |

---

## 2. Reserve-Baseline Cross-Check & Council Continuity (`A1`, `A4`)

To verify continuity with the existing institutional executable spec (`CHECKER = "finite-institution/1"`, [institution_checker.py](../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/institution_checker.py), [institution.md](../../../documentation/programme/institution.md)):

- `institutional_correction_check.py` runs `witnessed_decisions.institution.audit()` on the shared institutional fixture and verifies identically: `checker_passed: true`, `counts: {"false": 20, "true": 101}` (`121` total compatible reserve states), `verdict: "underdetermined"`, and `authorization: "denied"`.
- In alignment with [Paper 002](../030_institutions_that_can_know/README.md) §§6.2–6.5 (`Anomalon Councils`, `AuthorityEffect: None`), council roles and internal ritual or secular consensus never elevate authority or close underdetermination on their own: breaking shared-ancestry consensus requires lineage deduplication plus external probing (`external_probe_breaks_false_consensus`), and preserving future self-correction under asymmetric review burdens requires retained dissent logs (`retained_dissent_enables_reopen`).
- This connects directly with the erratum note in [difference_and_experience_manifesto.md](../../../documentation/difference_and_experience_manifesto.md) §3B–C: consensus or internal translation commutation alone can remain wrong (`zero_internal_disagreement_with_all_wrong`) until bound to an external target check.

---

## 3. Claim Hygiene Summary

1. **What this supports:** Supports `9` formal Lean theorems and deterministic finite witnesses showing that cloned ancestry preserves kernel equivalence without increasing epistemic independence, zero internal disagreement can coexist with unanimous error across identically structured secular and traditional hierarchies until an external probe intervenes, locally valid composition stages can still introduce global collisions (remediated via joint refinement), and retaining dissent preserves later reopenability even when asymmetric challenger thresholds block immediate reversal.
2. **What it does not support:** Does not constitute a sociology, theology, or empirical study of historical institutions, religious organizations, or peer-review boards.
3. **Narrowest defensible claim:** In finite models of institutional testimony aggregation and challenge rules, shared lineage, unprobed internal agreement, multi-stage loss of global injectivity, and unrecorded dissent produce measurable structural failures of error correction independent of institutional label.
4. **Next test needed:** Evaluate multi-stage council workflows on historical repository PR/ADR review threads to test whether explicit lineage tagging and preserved minority objections predict later issue detection.
