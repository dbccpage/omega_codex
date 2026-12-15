# Sprint 120 Quality Gates

**Sprint:** 120 — "Proof of Life"
**Date:** 2026-02-05
**Enforced By:** Blackrod

---

## Gate Definitions

### G1: Content Completeness (Cartographer L1)

**Criteria:** All 20 lesson sections claimed in BLOB-2 exist as files.
**Measurement:** `validate_l1()` returns `l1_pass == l1_checks`
**Threshold:** 100% (20/20 files)
**Enforcer:** Cartographer
**Story:** STORY-120-001, verified by STORY-120-002

### G2: Schema Validity (Cartographer L2)

**Criteria:** All lesson files are non-empty valid markdown with heading structure.
**Measurement:** `validate_l2()` returns `l2_pass == l2_checks`
**Threshold:** 100% (20/20 valid)
**Enforcer:** Cartographer
**Story:** STORY-120-001, verified by STORY-120-002

### G3: Educational Quality (Pedagogy Rubric)

**Criteria:** 5-dimension rubric scores for each section.
**Measurement:** Manual pedagogy agent review
**Thresholds:**
- Overall score >= 3.0 (out of 5.0)
- No single dimension < 2.0
- Dimensions: Clarity, Accuracy, Prerequisites, Engagement, Atomicity
**Enforcer:** Pedagogy Agent
**Story:** STORY-120-003

### G4: Congruence Score (Cartographer Integrated)

**Criteria:** Combined L1+L2 congruence score.
**Measurement:** `validate_blob_integrity()` returns `result.score >= 0.9`
**Threshold:** >= 0.9
**Enforcer:** Cartographer
**Story:** STORY-120-002

### G5: WordPress Draft (E2E Verification)

**Criteria:** WordPress publisher can create a draft post via REST API.
**Measurement:** E2E test passes with HTTP 201 response
**Threshold:** Test passes (draft created, verified via API query)
**Enforcer:** pytest
**Story:** STORY-120-004

### G6: CI Green (All Tests Pass)

**Criteria:** Full local CI pipeline passes.
**Measurement:** `python scripts/local_ci.py` exits 0
**Threshold:** All jobs green (lint, type-check, test, security, build)
**Enforcer:** local_ci.py
**Story:** All stories

---

## Gate Enforcement Order

```
STORY-120-001 complete
  └─> G1 (files exist) ─> G2 (schema valid)
        └─> STORY-120-003 (pedagogy review)
              └─> G3 (rubric >= 3.0)
                    └─> STORY-120-002 (Cartographer integration)
                          └─> G4 (congruence >= 0.9)

STORY-120-004 (parallel track)
  └─> G5 (WordPress draft)

All stories complete
  └─> G6 (CI green)
```

---

## Failure Response

| Gate | If Failed | Action |
|------|-----------|--------|
| G1 | Missing files | Produce missing sections before proceeding |
| G2 | Invalid schema | Fix markdown structure (add headings, LOs) |
| G3 | Rubric < 3.0 | Revise flagged sections per pedagogy recommendations |
| G4 | Congruence < 0.9 | Identify failures from `result.failures`, fix individually |
| G5 | WordPress E2E fails | Check Docker, credentials, API endpoint |
| G6 | CI fails | Fix lint/type/test errors before sprint completion |
