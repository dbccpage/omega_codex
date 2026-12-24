# Sprint 087-0: Cleanup Sprint

**Source:** Sprint 087 Retrospective Action Items
**Date:** 2026-01-31
**Status:** DRAFT
**Type:** Cleanup Sprint

---

## Sprint Goal

> Address action items from Sprint 087 retrospective: create sources coverage tracking for physics content.

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-087-0-001: Create sources coverage checklist | 2 | P2 | developers_dev | Retro Action #1 |

**Total Points:** 2

---

## Stories

### STORY-087-0-001: Create Sources Coverage Checklist

**As a** content maintainer
**I want** a checklist tracking which physics sections have sources footers
**So that** future work can efficiently target sections needing citations

#### Acceptance Criteria

- [ ] Create sources_coverage_checklist.md in triangles_distinction_to_everything/
- [ ] List all physics-heavy sections by lesson
- [ ] Mark sections with sources as complete
- [ ] Mark sections needing sources as pending
- [ ] Include format specification for sources footer

#### Technical Notes

Sections already with sources:
- lesson_002/en/002.45_qubit_dial.md ✓
- lesson_002/en/002.47_bloch_sphere_preview.md ✓
- lesson_003/en/003.04_symmetry_and_conservation_laws.md ✓
- lesson_003/en/003.06_symmetry_breaking.md ✓
- lesson_003/en/003.09_quantum_symmetry_operators.md ✓
- lesson_003/en/003.10_eigenstates_and_eigenvalues.md ✓
- lesson_003/en/003.11_double_well_example.md ✓
- lesson_004/en/004.07_first_hint_nature_conserves.md ✓
- lesson_009/en/009.3_sound_light_probability_all_waves.md ✓
- lesson_018/en/018.3_complex_numbers_in_physics.md ✓

Location: `anomalon/triangles_distinction_to_everything/`

#### Test Requirements

- [ ] Test type: Manual verification
- [ ] Validation: Checklist accurately reflects source coverage

#### Estimate

- Points: 2
- Complexity: Low

---

## Quality Gates

| Gate | Threshold | Status |
|------|-----------|--------|
| Checklist created | Exists | Pending |
| Accuracy | Matches actual files | Pending |

---

## Out of Scope

- Actually adding sources to uncovered sections (future sprint)
- v4 upgrades beyond lesson_002 (future sprint)

---

*Sprint 087-0 plan created 2026-01-31*
