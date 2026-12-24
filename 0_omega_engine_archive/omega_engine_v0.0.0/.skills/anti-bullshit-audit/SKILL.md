---
name: anti-bullshit-audit
description: Audits claims for evidence, uncertainty, and verifiability. Converts assertions into falsifiable statements, attaches sources, identifies telemetry gaps, and defines a verification path. Detects social distortion (status theater, approval-seeking) without personal attacks. Triggers on "audit this claim", "bullshit check", "truth audit", "verify", "sounds too smooth", "confidence without data".
---

# Anti-Bullshit Audit (Claims → Evidence → Uncertainty → Verification Path)

This skill protects the organization from **reality distortion**: confident statements without support, ambiguous claims that cannot be tested, and status theater substituting for outcomes.

It is respectful and blameless. It targets **claims and systems**, not people’s dignity.

---

## Prime Directive

**Prefer uncomfortable truth over comfortable theater.**  
If something is unknown, say so. If data is noisy, show ranges. If verification is hard, define the path.

---

## When to Use

Use when:
- a claim has high stakes (cost, reliability, security, reputational impact)
- someone expresses high confidence without evidence
- decisions are being made on summaries without artifacts
- results sound “too smooth” or overly certain
- conflicting accounts exist across teams/councils

Do NOT use when:
- the goal is to shame individuals
- no verification is possible and no action can create verification (in that case: label as “unverifiable” and stop)

---

## Inputs

Minimum:
- The claim(s) to audit (verbatim if possible)
- Claimed source(s): dashboards, docs, incidents, experiments, user reports

Optional:
- Decision context: what decision depends on this claim
- Time window and baseline period
- Relevant Event Spine refs (if available)

---

## Claim Types (Classify Before Auditing)

- **Descriptive**: “X is happening.”
- **Causal**: “X causes Y.”
- **Predictive**: “If we do X, Y will happen.”
- **Normative**: “We should do X.”
- **Comparative**: “X is better than Y.”

The audit approach depends on the type.

---

## Procedure

### Step 1) Capture the Claim Precisely
Write the claim in a falsifiable form:
- include scope (what systems/teams/users)
- include timeframe
- include metric definitions
- remove vague adjectives (“fast”, “stable”, “better”) unless defined

**Example**
- Vague: “The platform is stable now.”
- Auditable: “Over the last 14 days, Sev2+ incidents on Platform X dropped from 6±1 to 1±1, and error budget burn is <10% (confidence: medium; dashboards A/B).”

### Step 2) Attach Evidence (or Admit It’s Missing)
Evidence must be one of:
- metric / dashboard
- incident/postmortem
- experiment result
- customer/user report
- code diff / config change
- ticket / decision log

If evidence is missing:
- label as **EVIDENCE_MISSING**
- create an action to obtain it
- downgrade decision confidence accordingly

### Step 3) Add Uncertainty Explicitly
For each key number or assertion:
- include range, error bars, or confidence level:
  - **High**: multiple independent sources, clean definitions, good sample size
  - **Medium**: partial sources, some assumptions, moderate sample size
  - **Low**: anecdotal, unclear definitions, noisy metrics, small sample

Also list assumptions and known blind spots.

### Step 4) Define the Verification Path
A claim is only useful if it can be verified.

Produce:
- **How to verify** (steps)
- **What artifact proves it** (refs)
- **What would falsify it**
- **When we will re-check** (date)
- **Who owns verification** (DRI)

If verification requires new telemetry:
- label **TELEMETRY_GAP**
- create an action to instrument

### Step 5) Detect Distortion Patterns (Neutral Labels)
Flag if present:
- **Unsupported certainty**
- **Cherry-picking**
- **Metric misuse** (wrong denominator, definition drift, Goodhart risk)
- **Ownership diffusion**
- **Scope fog**
- **Status theater**
- **Risk denial** (no rollback, no worst case)
- **Appeal to authority** (“X said so”) without artifacts

For each flag, suggest the smallest correction that restores reality.

---

## Outputs (MANDATORY)

### A) Claim Audit Table (preferred)
For each claim:
- Claim (falsifiable)
- Type (descriptive/causal/predictive/normative/comparative)
- Evidence refs
- Uncertainty (range/confidence + assumptions)
- Verification path (steps + DRI + re-check date)
- Falsification condition
- Distortion flags (if any)

### B) Decision Readiness
- READY: sufficient evidence + bounded uncertainty + verification defined
- NOT READY: missing evidence/telemetry; list unblock actions

### C) Action Items
- instrument / gather data / run experiment / write brief
- each with DRI + due date + success criteria

---

## “Hard Questions” Toolkit (Use 2–4)

- What would falsify this?
- Show the artifact. If none exists, why?
- What is the error range/confidence?
- What changed since last time (delta)?
- What is the base rate / historical comparison?
- Which metric definition are we using and who owns it?
- If we’re wrong, what’s the cost and blast radius?
- Who owns verification and when do we re-check?

---

## Event Spine (Recommended Emits)

- CLAIM_RECORDED
- CLAIM_VERIFIED / CLAIM_FALSIFIED
- TELEMETRY_GAP_FOUND
- ACTION_ITEM_CREATED
- DECISION_READY / DECISION_BLOCKED

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-cc | Root council governance (parent) |
| cc-chair | Meeting engine with truth audit |
| consequence-design | Consequences for distortion patterns |
| triad-inquiry | Unknowns → experiments |
| cross-council-symmetry | Cross-council claim verification |
| blackrod-followthrough | Commitment verification |

**Family:** procurator-cc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: RESPECT_REQUIRED, EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, NO_STATUS_THEATER, HONESTY_REQUIRED, NO_DECEPTION, FAILURE_ACCEPTED

Summary:
- RESPECT_REQUIRED: challenge claims, not character
- EVIDENCE_FIRST: no "trust me"
- UNCERTAINTY_EXPLICIT: ranges/confidence/assumptions for key assertions
- NO_STATUS_THEATER: outcomes or it's noise
- HONESTY_REQUIRED: normalize "unknown"
- NO_DECEPTION: verify with artifacts; no trickery
- FAILURE_ACCEPTED: falsification is data; learn and adapt
