# Improve Autoskill Report

**Date:** 2026-02-10  
**Analysis Period:** 2025-12-12 to 2026-02-10 (60 days)  
**Sessions Analyzed:** Git history (~35 autoskill-related commits); Sprint 132 deep-dive (2026-02-08); Sprint 138 execution (no autoskill run)

---

## Performance Metrics

| Metric | Current | Target | Status |
|--------|---------|--------|--------|
| Acceptance Rate | Not measured (no proposal log) | >70% | — |
| Precision | Not measured | >80% | — |
| Recall | ~45% (Sprint 132 report); 25% in migration session | >60% | ✗ |
| Confidence Calibration | HIGH > MEDIUM (per skill) | HIGH>MEDIUM | ✓ |

**Evidence:** Sprint 132 improve_autoskill_report.md: "Autoskill would catch 3 of 12 signals (25%)" in that session; "recall at ~45% against 60% target." No structured proposal log available; metrics inferred from git and prior reports.

---

## Signal Analysis

### High-Value Signals (keep)

- Tool rejections, PR review feedback, MCP tool errors, linter/formatter, workflow gates — all documented in autoskill with expected capture-rate impact.
- Error patterns, DB constraints, git state errors — high value; keep.

### Low-Value Signals (consider reviewing)

- Single implicit approvals (skill already downgrades; 35–40% acceptance in historical note).
- Manual skill edits: adjusted for sprint-driven changes (Sprint 082); exclude feat(sprint-X) from denominator.

### Missing Signals (add)

| Signal | Source | Impact |
|--------|--------|--------|
| **LLM hallucination pattern** | Sprint 132 report (2026-02-08) | 6/12 signals in migration session were hallucinations; 0% caught. P1 recommendation not yet in autoskill SKILL. |
| Sprint workflow entry-point web-edit scan | Sprint 112; added to autoskill | 0% web edit capture in 30 days; entry-point scan added — verify it is invoked. |
| BLOB/submission format errors | In skill | Ensure stop hook suggests autoskill when BLOB fails. |

### Signal Type Capture Rates (from Sprint 132 and skill)

| Signal Type | Captured (S132) | Missed (S132) | Rate | Target |
|-------------|------------------|---------------|------|--------|
| LLM Hallucination | 0 | 6 | 0% | NEW |
| Error patterns / Tool errors | 3 | 3 | 50% | 70%+ |
| Linter/Formatter | — | — | — | 75%+ |
| Build/CI | — | — | — | 70%+ |
| PR review feedback | — | — | — | 40%+ (Sprint 058) |
| Manual edits (adjusted) | — | — | ~79% adj. (Sprint 080) | 50%+ |

---

## Proposed Improvements

### Detection (autoskill SKILL.md)

1. **Add `llm_hallucination_pattern` signal type (P1 — from Sprint 132).**  
   Trigger: When LLM output (e.g. from tiered inference, migration, or codegen) contains phantom APIs, wrong dialect syntax, or invalid identifiers.  
   Capture: hallucination_type (phantom_api | syntax_bleed | semantic_error), source_model, pattern, correction.  
   Rationale: Sprint 132 session had 6 such signals; autoskill caught 0. Adding this would materially improve recall for migration/tiered-inference sessions.

2. **Confirm sprint workflow entry-point scan is active.**  
   Autoskill already says: when any sprint workflow skill runs, scan for GitHub web edits in last 7 days and suggest /autoskill. Verify sprint-planning, sprint-execution, sprint-review, sprint-retrospective skills actually run that scan (or add it if missing).

3. **Optional: Session-type tagging.**  
   When session involves "migration", "T-SQL", "PostgreSQL", "tiered inference", or "local model output", prompt for /autoskill with emphasis on error/hallucination patterns.

### Confidence (thresholds/filters)

1. **Keep** "repeated or general rule" and "new information" filters.  
2. **Consider:** For sessions where CI failed or linter was fixed, auto-suggest /autoskill with HIGH confidence that linter/CI signal is worth capturing (already in skill; ensure stop hook fires).

### Output (format/structure)

1. **Mandatory metrics block** — Already in autoskill; ensure every run emits Signal Type Breakdown so /improve-autoskill can compute capture rates when proposal log is absent.
2. **Add "Missed Signals" when known.** If session had errors/hallucinations that were fixed but not encoded, list them under "Missed (candidate for next run)" for transparency.

---

## Self-Reference Findings

1. **Could improve-autoskill's analysis methods improve autoskill's analysis methods?** Yes — improve-autoskill could run on a schedule (e.g. after each retro) and output a "Recommendations" file that autoskill's next run reads (e.g. "Consider adding these signal types").
2. **Are there patterns in improve-autoskill recommendations that should be automated?** Yes — when improve-autoskill identifies a missing signal type (e.g. llm_hallucination), that could create a backlog story or a PR to autoskill SKILL instead of relying on manual application.
3. **Is improve-autoskill following the same quality standards it recommends for autoskill?** Yes — evidence-based (Sprint 132 report, git log), metric-driven (recall, capture rate), specific proposals (exact signal name and capture format).

**Meta-recursive:** Improve-autoskill is under-invoked (Sprint 132). Recommendation: sprint-retrospective skill already says "run /improve-autoskill" in meta-learning step; enforce that step so every retro produces an improve-autoskill report.

---

## Implementation Priority

### P1 - High Impact

1. **Add `llm_hallucination_pattern` to autoskill** — Copy the proposed signal block from Sprint 132 report into autoskill SKILL.md under Signal Detection. Expected lift: +50% recall for migration/tiered-inference sessions.
2. **Invoke /improve-autoskill at end of every retrospective** — So recommendations (e.g. new signal types) are generated and not left to ad-hoc runs.

### P2 - Medium Impact

3. **Verify sprint workflow entry-point web-edit scan** — Ensure sprint-planning, sprint-review, sprint-execution, sprint-retrospective each run the 7-day web-edit scan and suggest /autoskill when edits found.
4. **Persist improve-autoskill output** — Save this report (or future runs) to `.anomalon/sprints/{N}/improve_autoskill_report.md` and link from retrospective Meta-Learning section.

### P3 - Experimental

5. **HallucinationGuard / Tier -1 lambda factory** (Sprint 132 P2–P3) — Backend registry of phantom APIs and syntax bleeds; autoskill writes to it when hallucination captured. Defer until llm_hallucination signal exists.
6. **Proposal log** — If autoskill runs start emitting machine-readable proposal + acceptance/rejection, /improve-autoskill could compute acceptance rate and precision without git heuristics.

---

## Summary

- **Recall** remains below 60% target; largest gap is **LLM hallucination** (0% caught in Sprint 132 session). Adding that signal type is the single highest-leverage change.
- **Improve-autoskill** is operational but under-invoked; tying it to sprint retrospective (mandatory meta-learning step) would close the loop.
- **Evidence:** Sprint 132 report (2026-02-08); git log (35+ autoskill-related commits); autoskill SKILL.md (no llm_hallucination yet).
- **Next:** Apply P1.1 (add llm_hallucination_pattern to autoskill) and P1.2 (retro always runs /improve-autoskill); re-measure recall after 2–3 sprints.
