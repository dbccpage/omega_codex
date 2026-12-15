# Multi-host skill census — SCALE-003

**Date (UTC):** 2026-08-05T02:11:16.561322+00:00
**AuthorityEffect:** `None`
**Sprint:** `sprint_ort_oears_scale_003_s2`

## Host skill counts

| Host | Skill dirs |
| --- | ---: |
| `.agents/skills` | 147 |
| `.claude/skills` | 156 |
| `.codex/skills` | 156 |
| `.grok/skills` | 156 |
| `.gemini/skills` | 154 |

## Gemini seat

- Path: `.gemini/skills`
- Exists: **True**
- Skill count: 154
- Admission: `admitted_packaging_S2`

## Presence gaps vs `.agents/skills`

### `.claude/skills`
- Missing vs agents (0): `—`
- Extra vs agents (9): `add-entity, add-feature, add-tests, algorithm-prime-000, clean-architecture-mono-repo-auditor, goo-admitted-skill-presence-auditor, goo-dual-home-math-surface-auditor, rip-searches-solvers, rip0tuft`

### `.codex/skills`
- Missing vs agents (0): `—`
- Extra vs agents (9): `add-entity, add-feature, add-tests, algorithm-prime-000, clean-architecture-mono-repo-auditor, goo-admitted-skill-presence-auditor, goo-dual-home-math-surface-auditor, rip-searches-solvers, rip0tuft`

### `.grok/skills`
- Missing vs agents (0): `—`
- Extra vs agents (9): `add-entity, add-feature, add-tests, algorithm-prime-000, clean-architecture-mono-repo-auditor, goo-admitted-skill-presence-auditor, goo-dual-home-math-surface-auditor, rip-searches-solvers, rip0tuft`

### `.gemini/skills`
- Missing vs agents (0): `—`
- Extra vs agents (7): `add-entity, add-feature, add-tests, algorithm-prime-000, clean-architecture-mono-repo-auditor, rip-searches-solvers, rip0tuft`

## Content drift vs agents (0 package×host rows)

### Focus family (rip/paper/techne/_shared/omc): **0** rows


## Nonclaims

- Census is measurement only; repair via sync_cross_host_skills.py.
- Gemini packaging seat ≠ Google Ultra product partnership.
- Skill package equality ≠ True-I3 board closed.

**Next:** `sprint_ort_oears_scale_003_s3` — repair 4-host parity.
