---
name: incident-management
description: Handle security incidents end-to-end including response playbooks and blameless postmortems. Use for incident procedures, postmortem writing, or IR training.
---

# Incident Management

Response playbooks (before) and postmortems (after) for security incidents.

## Response Playbook Template

```markdown
# Incident Response: [Incident Type]

## Severity Levels
| Level | Response Time | Escalation |
|-------|--------------|------------|
| P1 Critical | 15 min | On-call → Lead → Exec |
| P2 High | 1 hour | On-call → Lead |
| P3 Medium | 4 hours | On-call |
| P4 Low | Next business day | Queue |

## Response Steps
1. **Detect** - Alert triggered / report received
2. **Triage** - Assess severity, assign owner
3. **Contain** - Stop the bleeding
4. **Investigate** - Gather evidence, timeline
5. **Remediate** - Fix root cause
6. **Recover** - Restore services
7. **Document** - Write postmortem
```

## Postmortem Template

```markdown
# Postmortem: [Incident Title]

**Date:** YYYY-MM-DD
**Severity:** P1/P2/P3/P4
**Duration:** X hours
**Author:** [Name]

## Summary
[1-2 sentence description]

## Impact
- Users affected: X
- Data exposed: Y
- Revenue impact: $Z

## Timeline
| Time | Event |
|------|-------|
| HH:MM | First alert |
| HH:MM | Team engaged |
| HH:MM | Root cause identified |
| HH:MM | Remediation deployed |
| HH:MM | All-clear |

## Root Cause
[5 Whys analysis - focus on systems, not people]

## Action Items
| Action | Owner | Due |
|--------|-------|-----|
| [Fix] | [Name] | [Date] |

## Lessons Learned
- What went well
- What went poorly
- What we'll do differently
```

## Blameless Culture
- Focus on systems and processes, not individuals
- "How did the system allow this?" not "Who caused this?"
- Psychological safety enables honest retrospectives

## Related Skills

| Skill | Relationship |
|-------|--------------|
| vulnerability-management | Vulnerabilities may escalate to incidents |
| security-scan | Security scans may detect incident indicators |
| debug | Incident investigation uses debugging techniques |

**Family:** security (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: SECURITY_FIRST, EVIDENCE_BASED
