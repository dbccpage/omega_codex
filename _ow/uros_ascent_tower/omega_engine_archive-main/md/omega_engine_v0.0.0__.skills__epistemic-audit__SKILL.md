---
name: epistemic-audit
description: Stability scoring, fact-fidelity, and calibration checks. Use for reviewing claims, Brier score tracking, and identifying High-Functioning Delusions (HFD) in content and research.
tags: [Epistemics, Calibration, Brier Score, Truth, Audit]
---

# Epistemic Audit

Perform stability scoring and calibration checks on research nodes, blog posts, and agent predictions.

## Core Capabilities

### 1. Stability Scoring

Assign a "Stability Class" to any claim:

- **Axiomatic**: Mathematical truths, fundamental physics (e.g., Shannon's 1948 paper).
- **Established**: Peer-reviewed, reproducible experimental results.
- **Speculative**: Theoretical extensions with no empirical verification (e.g., Ruliad).
- **HFD (Delusional)**: Claims that break fundamental logic or have zero causal entropy.

### 2. Brier Score Calibration

Analyze an agent's historical predictions vs actual outcomes.

- **BrierScore = (p_success - actual)²**
- **Trend Analysis**: Is the agent becoming more or less calibrated over time?

### 3. Anti-Sycophancy Review

Check council discussions for "Confirmation Bias" and "Groupthink."

- Identify if an agent is simply agreeing with the "Leader" (Blackrod or Anomalon) without providing independent verification.

## Core Commands

### Audit a Post

```bash
# Analyze a blog post for epistemic quality
python scripts/epistemic_audit.py path/to/post.md --stability-check
```

### Check Calibration

```bash
# Get the Brier score for an agent over the last 30 days
mcp__agents__get_agent_calibration(agent_code="developers_dev", lookback_days=30)
```

## Validation Checklist

1. ✅ **M_gap Calculation**: Does the claim require a "Magic" shortcut?
2. ✅ **Provenance Check**: Is the computational work (history) verified?
3. ✅ **Certainty Tagging**: Are "I think" vs "I know" clearly distinguished?
4. ✅ **Adversarial Red-Teaming**: Did the Thanatos council review the vulnerability of this claim?

---

> *We are not maximizers of belief; we are minimizers of surprise.*
