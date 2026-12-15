# Sprint 315 Descoping Decisions

**Date:** 2026-03-21
**Sprint:** 315 — Domain Skills Completion + Oracle Hardening
**Decision Authority:** Sprint Planning (evidence-based)

## Descoping Criterion

A domain expert skill requires **at least 1 Lambda reference in the codex** to justify creation. Skills without Lambda backing are speculative and should not be created until Lambdas are added.

**Codex location:** `omega_core/src/ascent/.codex/lambdas.yaml`
**Lambda source:** `omega_core/src/ascent/algebra/lambdas/`

## Descoped Items

### 1. Geology Domain Skill (`/geology`)

| Field | Value |
|-------|-------|
| **Original plan** | Sprint 314 deferred to Sprint 315 |
| **Decision** | DESCOPE |
| **Evidence** | Zero Lambda references. No geological content exists anywhere in omega_core. |

**Executed grep output (Sprint 315-0, 2026-03-21):**

```
$ grep -ri "geolog" omega_core/src/ascent/.codex/lambdas.yaml
(0 results)

$ grep -ri "geolog" omega_core/src/ascent/algebra/lambdas/
(0 results)

$ grep -ri "geolog\|tectonic\|seismic\|mineral\|stratigraphy" omega_core/src/
(0 results)
```

All 3 commands confirmed: zero matches.

### 2. Geography Domain Skill (`/geography`)

| Field | Value |
|-------|-------|
| **Original plan** | Sprint 314 deferred to Sprint 315 |
| **Decision** | DESCOPE |
| **Evidence** | Zero Lambda references. No geographical content exists anywhere in omega_core. |

**Executed grep output (Sprint 315-0, 2026-03-21):**

```
$ grep -ri "geograph" omega_core/src/ascent/.codex/lambdas.yaml
(0 results)

$ grep -ri "geograph" omega_core/src/ascent/algebra/lambdas/
(0 results)

$ grep -ri "geograph\|cartograph\|GIS\|spatial.analysis" omega_core/src/
(0 results)
```

All 3 commands confirmed: zero matches. Note: word-boundary matching used for "GIS" to exclude false positives from "register", "regis*" etc.

### 3. Cosmology Standalone Skill (`/cosmology`)

| Field | Value |
|-------|-------|
| **Original plan** | Sprint 314 deferred to Sprint 315 |
| **Decision** | DESCOPE (already covered) |
| **Evidence** | `/physics --domain cosmo` fully covers cosmological content. Standalone skill would duplicate. |

**Executed grep output (Sprint 315-0, 2026-03-21):**

```
$ grep -i "cosmo\|FLRW\|Friedmann\|CCC\|Conformal.Cyclic" .claude/skills/physics/SKILL.md
Line 12:  --domain: ... cosmo
Line 38:  COSMO (Cosmology): FLRW metric, Friedmann equations, CCC, cosmic topology
Line 410: ### 20. Cosmology Verification
Line 412: FLRW Metric & Friedmann Equations:
Line 413: Is the FLRW metric ds^2 = -dt^2 + a(t)^2[...] correctly stated?
Line 414: Are both Friedmann equations consistently used?
Line 419: Conformal Cyclic Cosmology (CCC):
Line 487: ### COSMO Keywords
Line 488: Cosmology, FLRW, Friedmann equation, Hubble parameter, scale factor, ...
```

Cosmology is fully covered by `/physics --domain cosmo` (domain COSMO, section 20, dedicated lexicon). A standalone `/cosmology` skill would duplicate existing coverage without adding new verification capability.

## Re-entry Criteria

A descoped domain skill may be created in a future sprint if:

1. **Lambda evidence emerges:** A new Lambda is added to the codex that requires geological, geographical, or standalone cosmological verification not covered by existing skills.
2. **Domain threshold met:** The new Lambda content spans at least 1 domain with substantive verification checklists (not just keyword matching).
3. **Sprint planning approves:** The skill is included in a sprint plan with evidence-based justification.

## Items NOT Descoped

For completeness, the following deferred items from Sprint 314 were actioned in Sprint 315:

| Item | Sprint 315 Action | Evidence |
|------|-------------------|----------|
| `/oncology` | Created as `/medical` (broader scope) | L037 has `oncological_topology.rs`, `medical_optimization`, Ricci flow on tissue |
| `/russian-language` | Extended into `/linguistics --domain russian-lang` | L051 PDA for Russian gender agreement; L048 Cyrillic Fisher metric; below standalone threshold |
| Oracle refinements | Phase 0i verification procedure added | 3 walkthrough scenarios, operator checklist, coverage matrix |

## Audit Trail

| Action | Sprint | Story |
|--------|--------|-------|
| Items deferred | 314 | Sprint 314 retrospective |
| Evidence gathered | 315 | STORY-315-006 |
| Descoping documented | 315 | This document |
| Oracle routing updated | 315 | STORY-315-003 |
| Retrospective updated | 315 | STORY-315-006 |
