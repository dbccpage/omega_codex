---
name: improve-autoskill
description: Analyze autoskill performance and propose improvements to its detection and update mechanisms. Use when autoskill misses patterns, proposes low-quality updates, or needs calibration.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: meta-tooling
  uros_mapping: UROS-9
  families: [meta]
  status: Mature
  invariance_level: Tier 9
  codex_ref: tiers/t09_meta_orchestrator
  diamond_hardness: 10
```

# Improve Autoskill - Meta-Skill Optimizer

Analyze autoskill's effectiveness by reviewing its proposals, acceptance rates, and missed patterns. Proposes targeted improvements to autoskill's signal detection, confidence calibration, and output quality.

## Core Principle

> **The skill that learns should itself be learnable.**
> Autoskill's effectiveness is measurable - track it and improve it systematically.

## When to Activate

Trigger on explicit requests:

- "improve-autoskill", "calibrate autoskill", "autoskill isn't catching patterns"
- "autoskill proposals are low quality", "tune autoskill detection"
- When autoskill flags itself for improvement

**Proactive activation:**

- After sprint retrospectives (review autoskill effectiveness across sprint)
- When autoskill rejection rate exceeds 30%
- When same correction type occurs 3+ times without autoskill capture

**Do NOT activate:**

- For normal autoskill usage (use autoskill itself)
- When there are fewer than 5 autoskill sessions to analyze
- Without access to autoskill proposal history

## Analysis Workflow

### Step 1: Gather Autoskill History

Collect data from recent sessions:

**From git commits:**

```bash
git log --oneline --grep="autoskill" --since="30 days ago"
```

**From skill files:**

- Count of autoskill-attributed changes
- Sections most frequently modified
- Skills most frequently updated

**From session patterns:**

- Proposals accepted vs rejected
- HIGH vs MEDIUM confidence accuracy
- Self-improvement proposals

### Step 2: Analyze Effectiveness

Compute metrics:

| Metric | Calculation | Target |
|--------|-------------|--------|
| Acceptance Rate | accepted / proposed | > 70% |
| Precision | true positive / all positive | > 80% |
| Recall | caught / should have caught | > 60% |
| Confidence Calibration | HIGH accuracy vs MEDIUM accuracy | HIGH > MEDIUM |

**Signal quality analysis:**

- Which signal types have highest acceptance?
- Which signal types are frequently rejected?
- Are there pattern types autoskill misses?

**Signal types to track (from Sprint 058 capture rate improvements):**

| Category | Signal Type | Expected Lift |
|----------|-------------|---------------|
| HIGH | MCP Tool Errors | +10-15% |
| HIGH | LLM Hallucinations (Phantom API/Syntax) | +15-20% |
| HIGH | Linter/Formatter Feedback | +8-12% |
| HIGH | Sovereign Header Violations (Rule 001/002) | +10-12% |
| HIGH | Build/CI Failures | +5-8% |
| MEDIUM | Type Checking Failures | +3-5% |
| MEDIUM | Security Scan Findings | +2-3% |
| MEDIUM | Database Constraint Violations | +3-5% |
| MEDIUM | Agent/Skill Invocation Failures | +2-4% |
| LOW | Manual Skill Edits | +1-2% |
| HIGH | Passive Rejection Patterns | +5-10% |

**Target:** Improve capture rate from 18.5% baseline to 50%+

### Step 3: Identify Improvements

Categorize improvement opportunities:

**Detection improvements:**

- New signal types to add
- Signal types to remove or downweight
- Pattern matching refinements

**Confidence calibration:**

- Adjust HIGH/MEDIUM thresholds
- Add conditions for confidence assignment
- Review 4-question filter effectiveness

**Output improvements:**

- Format changes for clarity
- Grouping or ordering changes
- Integration point updates

### Step 4: Self-Reference Check

**MANDATORY at end of every analysis:**

```markdown
## Self-Reference Check

1. Could improve-autoskill's analysis methods improve autoskill's analysis methods? [y/n]
2. Are there patterns in improve-autoskill recommendations that should be automated? [y/n]
3. Is improve-autoskill following the same quality standards it recommends for autoskill? [y/n]
4. Does improve-autoskill satisfy **Rule 011** (Self-Evolution)? [y/n]

If any answer is "yes" (or "no" for #4) → include self-modification proposal
```

**Meta-recursive patterns:**

- improve-autoskill catches autoskill gaps → autoskill should catch similar gaps
- improve-autoskill has detection logic → should this logic be in autoskill?
- improve-autoskill uses metrics → should autoskill track metrics?

## Output Format

```markdown
# Improve Autoskill Report

**Date**: [date]
**Analysis Period**: [date range]
**Sessions Analyzed**: [count]

## Performance Metrics

| Metric | Current | Target | Status |
|--------|---------|--------|--------|
| Acceptance Rate | [%] | >70% | [✓/✗] |
| Precision | [%] | >80% | [✓/✗] |
| Recall | [%] | >60% | [✓/✗] |
| Confidence Calibration | [ratio] | HIGH>MEDIUM | [✓/✗] |

## Signal Analysis

### High-Value Signals (keep)
- [signal type]: [acceptance rate]

### Low-Value Signals (consider removing)
- [signal type]: [acceptance rate]

### Missing Signals (add)
- [pattern autoskill missed]

### Signal Type Capture Rates (track against target)

| Signal Type | Captured | Missed | Rate | Target |
|-------------|----------|--------|------|--------|
| MCP Tool Errors | [N] | [N] | [%] | 80%+ |
| Linter/Formatter | [N] | [N] | [%] | 75%+ |
| Build/CI Failures | [N] | [N] | [%] | 70%+ |
| Type Checking | [N] | [N] | [%] | 60%+ |
| Security Scans | [N] | [N] | [%] | 70%+ |
| DB Constraints | [N] | [N] | [%] | 65%+ |
| Agent/Skill Invocations | [N] | [N] | [%] | 70%+ |
| Manual Edits | [N] | [N] | [%] | 50%+ |
| Passive Rejections | [N] | [N] | [%] | 40%+ |

## Proposed Improvements

### Detection (autoskill SKILL.md)
1. [specific edit with rationale]

### Confidence (thresholds/filters)
1. [specific adjustment]

### Output (format/structure)
1. [specific change]

## Self-Reference Findings

- Patterns applicable to improve-autoskill: [count]
- Self-improvements proposed: [count]
- Meta-recursive opportunities: [list]

## Implementation Priority

### P1 - High Impact
1. [improvement with expected metric lift]

### P2 - Medium Impact
1. [improvement]

### P3 - Experimental
1. [improvement to test]
```

## Integration Points

### With autoskill

Primary integration - improve-autoskill exists to improve autoskill:

1. Receive flags from autoskill's self-reference check
2. Analyze autoskill proposal patterns
3. Propose edits to autoskill's SKILL.md
4. Track improvement effectiveness over time

### With symmetry-hunter

Receive pattern data for autoskill analysis:

1. Does autoskill catch patterns symmetry-hunter finds?
2. Are there structural patterns autoskill should detect?
3. Should autoskill's structure match recommendations?

### With meta_skill_template

Ensure autoskill stays compliant:

1. Verify autoskill has all required sections
2. Check constraint coverage
3. Validate self-reference implementation

## Related Skills

| Skill | Relationship |
|-------|--------------|
| autoskill | Primary target for optimization |
| symmetry-hunter | Provides cross-skill pattern data |
| review-skills | Identifies skill quality issues |
| sprint-retrospective | Trigger point for autoskill analysis |

**Family:** meta (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: SELF_REFERENCE, EVIDENCE_BASED, APPROVAL_REQUIRED, ROI_FOCUSED

Summary:

- Always check if improvements apply to improve-autoskill itself (SELF_REFERENCE)
- All proposals must cite specific evidence from autoskill sessions (EVIDENCE_BASED)
- Wait for explicit approval before editing autoskill (APPROVAL_REQUIRED)
- Improvements must reduce complexity or increase effectiveness (ROI_FOCUSED)

## Example Session

```
User: /improve-autoskill

Claude: Analyzing autoskill effectiveness over the past 30 days...

# Improve Autoskill Report

**Date**: 2026-01-16
**Analysis Period**: 2025-12-17 to 2026-01-16
**Sessions Analyzed**: 12

## Performance Metrics

| Metric | Current | Target | Status |
|--------|---------|--------|--------|
| Acceptance Rate | 75% | >70% | ✓ |
| Precision | 82% | >80% | ✓ |
| Recall | 45% | >60% | ✗ |
| Confidence Calibration | 1.2x | HIGH>MEDIUM | ✓ |

## Signal Analysis

### High-Value Signals (keep)
- Tool rejections: 95% acceptance
- Repeated patterns: 88% acceptance
- Error patterns: 80% acceptance

### Low-Value Signals (consider removing)
- Single corrections without "always": 40% acceptance
- Implicit approvals: 35% acceptance

### Missing Signals (add)
- CLAUDE.md edits not propagated to skills (3 instances)
- MCP tool errors not captured (2 instances)
- Constraint violations not detected

## Proposed Improvements

### Detection (autoskill SKILL.md)
1. Add explicit CLAUDE.md monitoring section (missed 3 learnings)
2. Add MCP error pattern detection (missed 2 patterns)

### Confidence (thresholds/filters)
1. Require "always" or 2x repetition for HIGH confidence
2. Downgrade single implicit approvals to excluded

### Output (format/structure)
1. Add "Missed Patterns" section for transparency

## Self-Reference Findings

- Patterns applicable to improve-autoskill: 1
- Self-improvements proposed: 1
- Meta-recursive opportunities: Add metrics tracking to improve-autoskill

## Implementation Priority

### P1 - High Impact
1. CLAUDE.md monitoring (+15% estimated recall lift)

### P2 - Medium Impact
1. Confidence threshold adjustment (+5% precision)

### P3 - Experimental
1. Metrics tracking in autoskill output
```
