---
name: cross-council-symmetry
description: Detects drift, conflicts, duplication, and missing interfaces between councils. Builds a shared “council contract map,” surfaces symmetry breaks (standards divergence, decision contradictions), and routes escalations with evidence. Triggers on "council drift", "cross-council", "alignment", "conflict between councils", "symmetry break", "root council coherence".
---

# Cross-Council Symmetry (Drift Detection + Alignment)

This skill makes the organization legible at the council layer. It detects when sub-councils are evolving incompatible rules, duplicating work, or leaving gaps—and then turns that into **alignment actions** rather than endless meetings.

Symmetry is treated as a compression mechanism: shared invariants reduce coordination cost. Symmetry breaks are treated as signals: either accidental inconsistency (fix it) or a real boundary (name it and manage it).

---

## When to Use

Use when:
- Two or more councils disagree (explicitly or by behavior)
- Standards or templates drift across councils
- Decisions appear contradictory across time or domains
- Work is duplicated across councils
- A system spans multiple councils and keeps failing at the interfaces

Do NOT use when:
- The issue is isolated inside a single council (use that council’s governance skill)
- There is no evidence or artifacts to compare (request artifacts first)

---

## Inputs (Artifacts Preferred)

Minimum:
- Council identifiers involved
- The specific drift/conflict question
- Relevant artifacts:
  - decision logs / ADR-lite entries
  - standards docs / templates
  - action registers
  - incident/postmortem links (if applicable)
  - meeting notes or briefs

Optional:
- Time window + baseline window
- Event Spine refs (if available)

If artifacts are missing:
- label TELEMETRY_GAP / ARTIFACT_GAP
- create an action to collect them

---

## Procedure

### Step 1) Build the Council Contract Map (lightweight)
For each council:
- Mandate / decision rights
- Primary artifacts (decision log, standards, templates)
- Key metrics (what it optimizes)
- Interfaces (what other councils depend on)

### Step 2) Compare for Symmetry & Breaks
Check:
1) **Standards alignment**
   - naming, structure, constraints, templates
2) **Decision consistency**
   - contradictions or collisions
3) **Interface clarity**
   - handoffs, owners, SLAs, review cadences
4) **Duplication**
   - same work being done in parallel
5) **Gaps**
   - important work nobody owns

### Step 3) Classify Findings
Each finding is either:
- **Accidental inconsistency** (should be standardized)
- **Meaningful boundary** (keep variation, but document interface contract)
- **Missing governance** (create a council rule/artifact)
- **Conflict of incentives** (requires consequence design)

### Step 4) Propose Alignment Actions (no edits without approval)
For each finding:
- propose smallest effective action:
  - shared template section
  - shared metric definition
  - explicit interface contract (DRI + SLA + review cadence)
  - decision reconciliation session (timeboxed)
  - de-duplication: single owner council + consult others
  - escalation to root council (Procurator-CC)

### Step 5) Route Escalations
- If family/template drift → escalate to symmetry-hunter
- If repeated rejections/missed signal → improve-autoskill
- If policy/ownership misalignment → consequence-design
- If decisions conflict and stakes are high → cc-chair / procurator-cc

---

## Outputs (MANDATORY)

### A) Cross-Council Symmetry Report
- Councils in scope
- Contract map summary (1–2 bullets per council)
- Drift/conflicts found (ranked)
  - type: drift | contradiction | duplication | gap | interface failure
  - evidence refs
  - hypothesis: accidental inconsistency vs meaningful boundary
  - proposed alignment action
  - DRI + review date

### B) Interface Contracts (if needed)
For each interface:
- What flows across (artifact, decision, service)
- Owner council + DRI
- SLA/SLO (if applicable)
- Review cadence
- Escalation path

### C) Action Register Entries
Owners, due dates, success criteria.

---

## Event Spine (Recommended Emits)

- COUNCIL_CONTRACT_UPDATED
- DRIFT_DETECTED
- DECISION_CONFLICT_FOUND
- INTERFACE_CONTRACT_CREATED
- ACTION_ITEM_CREATED
- ESCALATION

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-cc | Root council governance (parent) |
| cc-chair | Council session alignment |
| anti-bullshit-audit | Verify council claims |
| consequence-design | Incentive alignment |
| triad-inquiry | Cross-council unknowns |
| blackrod-followthrough | Interface contract enforcement |

**Family:** procurator-cc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: RESPECT_REQUIRED, EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, PRESERVE_VARIATION, NO_STATUS_THEATER, NO_OWNERSHIP_FOG

Summary:
- RESPECT_REQUIRED
- EVIDENCE_FIRST
- UNCERTAINTY_EXPLICIT (confidence levels for qualitative drift)
- PRESERVE_VARIATION (don't standardize away meaningful boundaries)
- NO_STATUS_THEATER (reports must lead to actions)
- NO_OWNERSHIP_FOG
