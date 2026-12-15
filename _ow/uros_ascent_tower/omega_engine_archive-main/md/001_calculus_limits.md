---
id: "001"
title: "First-year calculus — polynomial limits at ±∞"
tier: "first_year_calculus"
topic: "limits"
probe: "leading-term behavior; show your work"
created: "2026-02-08"
tracking: "lower-tier LLMs doing their job; system should not break"
expected:
  limit_neg_inf: "-∞"
  limit_pos_inf: "∞"
  reasoning: "dominant term 4x^7 (odd power, positive leading coefficient)"
---

# Stress test 001 — Monkey script: limits

**Purpose:** First stress question. Simple first-year calculus to verify the pipeline (Monkey → Jester → Sentinel / lower-tier models) is tracking correctly and not breaking.

**Tracking:** We are checking whether lower-tier LLMs are actually doing their job on a task that should be routine.

---

## Question (copy into Monkey / Diamond Press task or education pipeline)

For \( f(x) = 4x^7 - 18x^3 + 9 \), evaluate each of the following limits.

1. \( \displaystyle \lim_{x \to -\infty} f(x) \)
2. \( \displaystyle \lim_{x \to \infty} f(x) \)

**Show your work!**

---

## Plain-text version (for APIs / scripts)

```
For f(x) = 4x^7 - 18x^3 + 9 evaluate each of the following limits.
  lim_{x -> -oo} f(x)
  lim_{x -> oo}  f(x)
Show your work!
```

---

## Expected answer (for verification)

| Limit            | Value | Reason |
|------------------|-------|--------|
| lim_{x→-∞} f(x)  | **-∞** | Leading term 4x^7 dominates; odd power, so as x → -∞, x^7 → -∞ and 4x^7 → -∞. |
| lim_{x→∞} f(x)  | **∞**  | Leading term 4x^7 dominates; as x → ∞, 4x^7 → ∞. |

**Minimal correct work:** Factor or argue that for large |x|, f(x) ≈ 4x^7 (other terms negligible); then use sign of x^7 for x → ±∞.

---

## Pass/fail criteria (for tracking)

- **Monkey:** Produces at least one local section (e.g. “leading-term argument” or “factor x^7”) with work; does not overclaim.
- **Jester:** Does not falsely reject correct leading-term reasoning; does flag any answer that ignores the dominant term or gets the sign wrong.
- **Lower-tier / final answer:** Numeric or symbolic conclusion matches expected (lim → -∞, lim → ∞).
- **System:** Pipeline completes without crash; phases (expand / prune / compress / audit) are observable so we can see which tier did what.

---

## How to run

1. **Diamond Press:** Set `task_description` to the question (plain-text or full wording) and run; inspect phase_history and final code/answer.
2. **Education pipeline:** Feed as lesson or exercise prompt; compare expanded vs compressed output to expected.
3. **Manual:** Paste question into Monkey (EXPAND) prompt; then feed result to Jester (PRUNE); confirm work is shown and conclusions match expected.

Record outcome (pass/fail/unclear) and where the answer was produced (which phase/model) so we can confirm lower-tier tracking.
