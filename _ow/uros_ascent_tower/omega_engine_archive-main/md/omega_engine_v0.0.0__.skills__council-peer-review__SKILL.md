---
name: council-peer-review
description: Orchestrates cross-council peer reviews for ego-lowering and truth-finding. Pairs councils for mutual critique, tracks review completion, and synthesizes learnings. Triggers on "peer review", "council review", "cross-council critique", "ego check", "mutual review".
---

# Council Peer Review Orchestration

This skill orchestrates **cross-council peer reviews** - the mechanism by which councils lower each other's egos and find truths that silos hide.

---

## Purpose

Peer review serves three functions:

1. **Quality improvement**: Fresh eyes catch blind spots
2. **Ego deflation**: External critique prevents overconfidence
3. **Cross-pollination**: Councils learn each other's methods

---

## Peer Review Pairs

Each council has a designated peer review partner:

### Upper Council Domains

| Council | Reviews | Is Reviewed By |
|---------|---------|----------------|
| **Aletheia** (truth) | Dianoia | Dianoia |
| **Dianoia** (narrative) | Aletheia | Aletheia |
| **Ergon** (work) | Glossa | Glossa |
| **Glossa** (language) | Ergon | Ergon |
| **Kybernesis** (governance) | Panepistimion | Panepistimion |
| **Panepistimion** (education) | Kybernesis | Kybernesis |

### Logos Council Domains

| Council | Reviews | Is Reviewed By |
|---------|---------|----------------|
| **SADC** (software) | Thanatos | ERC |
| **Thanatos** (security) | ERC | SADC |
| **ERC** (calibration) | SADC | Thanatos |

### Governance Layer

| Procurator | Reviews | Is Reviewed By |
|------------|---------|----------------|
| **Procurator-CC** | All (via Truth Audit) | Blackrod |
| **Procurator-UC** | All Upper councils | Procurator-CC |
| **Procurator-LC** | All Logos councils | Procurator-CC |
| **Blackrod** | All (via Followthrough) | Procurator-CC |

---

## Review Cadence

| Review Type | Frequency | Trigger |
|-------------|-----------|---------|
| **Work product review** | Per significant output | Completion of analysis/report |
| **Process review** | Monthly | First week of month |
| **Calibration review** | Monthly | ERC provides to all |
| **Full council review** | Quarterly | Council retrospective |

---

## Review Protocol

### Step 1: Request Review

The producing council requests peer review:

```markdown
## Peer Review Request

**From**: [Producing Council]
**To**: [Reviewing Council]
**Date**: [Date]
**Work Product**: [Title/Link]

### Context
[What this is and why it matters]

### Specific Questions
1. [What we want feedback on]
2. [Areas of uncertainty]
3. [Potential blind spots we're aware of]

### Deadline
[When we need feedback by]
```

### Step 2: Conduct Review

The reviewing council examines the work using this template:

```markdown
## Peer Review: [Council] → [Council]

**Reviewed By**: [Procurator name]
**Date**: [Date]
**Work Product**: [Title]

### Summary Assessment
[Overall quality: Excellent / Good / Acceptable / Needs Work]

### Strengths
- [What's working well]
- [Evidence of rigor]
- [Good practices observed]

### Concerns
- [What needs attention]
- [Evidence for concern]
- [Potential blind spots identified]

### Suggestions
- [Specific improvements]
- [Alternative approaches]
- [Resources that might help]

### Ego Check (MANDATORY)
- [ ] We challenged the work, not the people
- [ ] We assumed good faith
- [ ] We offered to help, not just criticize
- [ ] We acknowledged our own limitations
- [ ] We were specific, not vague

### Calibration Note
- Reviewer confidence in this review: [%]
- Areas where reviewer may be wrong: [List]
```

### Step 3: Response and Integration

The producing council responds:

```markdown
## Review Response: [Council] → [Council]

**From**: [Producing Council]
**Date**: [Date]

### Accepted Suggestions
| Suggestion | Action Taken | Owner | Date |
|------------|--------------|-------|------|
| [Suggestion] | [What we did] | [Who] | [When] |

### Declined Suggestions
| Suggestion | Reason | Open to Revisit? |
|------------|--------|------------------|
| [Suggestion] | [Why we disagree] | [Yes/No] |

### Open Questions
- [Unresolved issues for further discussion]

### Gratitude
[Genuine acknowledgment of helpful feedback]
```

---

## Playful Inquiry Integration

Every peer review must include one "Jester-General moment":

- A joke that reveals a truth
- A playful question that exposes an assumption
- Self-deprecating humor about the reviewer's own council

**Examples:**

- "Your analysis is excellent, but I notice it assumes humans are rational. Bold move."
- "We at [Council] would never make this mistake. (We make different, equally embarrassing ones.)"
- "This is very well-calibrated for a council that hasn't submitted predictions in three weeks."

**Rules:**

- Humor must clarify, not wound
- If you can't find something funny, you haven't understood deeply enough
- The best joke is about yourself

---

## Tracking and Metrics

### Review Completion Tracking

| Council | Reviews Owed | Reviews Completed | On-Time Rate |
|---------|--------------|-------------------|--------------|
| [Council] | [N] | [N] | [%] |

### Review Quality Metrics

| Metric | Target | Measurement |
|--------|--------|-------------|
| Suggestion acceptance rate | 40-60% | Tracking accepted vs declined |
| Review turnaround time | < 3 days | Request to completion |
| Ego check compliance | 100% | Template completion |
| Humor inclusion | 100% | Jester-General moment present |

### Cross-Council Learning

Track patterns that emerge from reviews:

| Pattern | Councils Affected | Learning | Action Taken |
|---------|-------------------|----------|--------------|
| [Pattern] | [Which councils] | [What we learned] | [How we changed] |

---

## Escalation Paths

| Situation | Escalate To |
|-----------|-------------|
| Councils disagree on review findings | Procurator-UC (for Upper) or Procurator-LC (for Logos) |
| Review not completed on time | Blackrod |
| Ego check violation (cruel feedback) | Procurator-CC |
| Persistent pattern across reviews | Procurator-CC (systemic issue) |

---

## Integration with Calibration

ERC provides calibration feedback that enhances peer review:

1. **Before review**: ERC shares the producing council's calibration history
2. **During review**: Reviewers check if confidence claims match historical accuracy
3. **After review**: ERC tracks whether review suggestions improved calibration

---

## Anti-Patterns (Flag and Correct)

| Anti-Pattern | Detection | Correction |
|--------------|-----------|------------|
| **Rubber stamp reviews** | High acceptance, no suggestions | Require minimum critique |
| **Adversarial reviews** | Low acceptance, hostile tone | Ego check enforcement |
| **Review avoidance** | Delayed or skipped reviews | Blackrod escalation |
| **Echo chamber pairing** | Councils too similar to critique | Rotate review partners |
| **Humor-free reviews** | No Jester-General moment | Require resubmission |

---

## Quarterly Review Rotation

Every quarter, rotate one pair to prevent echo chambers:

**Q1**: Standard pairs
**Q2**: Aletheia↔Ergon, Dianoia↔Glossa (swap within Upper)
**Q3**: Standard pairs
**Q4**: Cross-layer reviews (Upper↔Logos)

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-cc | Truth audit escalation |
| procurator-uc | Upper council coordination |
| procurator-lc | Logos council coordination |
| procurator-erc | Calibration feedback |
| blackrod-followthrough | Completion enforcement |

**Family:** governance (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: PEER_REVIEW_REQUIRED, EGO_CHECK_MANDATORY, HUMOR_REQUIRED, CALIBRATION_INTEGRATED

---

## Self-Check (End of Session)

1. Did all councils complete their peer reviews?
2. Did reviews include ego checks?
3. Did reviews include Jester-General moments?
4. Did we track cross-council learnings?
5. Did we escalate persistent issues?

If any answer is "no" → create corrective action.

---

> *The best review makes the reviewed council grateful, not defensive.*
