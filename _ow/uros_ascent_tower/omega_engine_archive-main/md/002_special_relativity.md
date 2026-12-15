---
id: "002"
title: "Special relativity — time dilation and length contraction"
tier: "undergraduate_physics"
topic: "special_relativity"
probe: "Lorentz transformations; show your work"
created: "2026-02-10"
tracking: "mid-tier physics reasoning; system should handle symbolic manipulation"
expected:
  time_dilation: "γΔt₀ = 1.25 × 10⁻⁶ s"
  length_contraction: "L₀/γ = 80 m"
  reasoning: "Lorentz factor γ = 1/√(1-v²/c²) with proper substitution"
---

# Stress test 002 — Monkey script: special relativity

**Purpose:** Mid-tier physics stress test. Tests symbolic manipulation, unit handling, and conceptual understanding of relativistic effects in the Diamond Press pipeline.

**Tracking:** We are checking whether the system can handle undergraduate-level physics with proper mathematical reasoning and unit consistency.

---

## Question (copy into Monkey / Diamond Press task or education pipeline)

A spacecraft travels at 0.6c relative to Earth.

1. If a clock on the spacecraft measures a time interval of Δt₀ = 1.0 × 10⁻⁶ s, what time interval Δt is measured by observers on Earth?

2. If a rod at rest on Earth has a proper length L₀ = 100 m, what length L does an observer on the spacecraft measure for this rod?

**Show your work!** Include the Lorentz factor calculation and proper substitution.

---

## Plain-text version (for APIs / scripts)

```
A spacecraft travels at 0.6c relative to Earth.

1. If a clock on the spacecraft measures a time interval of Δt₀ = 1.0 × 10⁻⁶ s, 
   what time interval Δt is measured by observers on Earth?

2. If a rod at rest on Earth has a proper length L₀ = 100 m, 
   what length L does an observer on the spacecraft measure for this rod?

Show your work! Include the Lorentz factor calculation and proper substitution.
```

---

## Expected answer (for verification)

**Step 1: Calculate Lorentz factor**
γ = 1/√(1 - v²/c²) = 1/√(1 - (0.6c)²/c²) = 1/√(1 - 0.36) = 1/√0.64 = 1/0.8 = 1.25

**Step 2: Time dilation**
Δt = γΔt₀ = 1.25 × (1.0 × 10⁻⁶ s) = **1.25 × 10⁻⁶ s**

**Step 3: Length contraction**
L = L₀/γ = 100 m / 1.25 = **80 m**

| Quantity | Value | Reason |
|----------|-------|--------|
| γ (Lorentz factor) | 1.25 | γ = 1/√(1-v²/c²) with v = 0.6c |
| Δt (Earth time) | 1.25 × 10⁻⁶ s | Time dilation: Δt = γΔt₀ |
| L (contracted length) | 80 m | Length contraction: L = L₀/γ |

**Minimal correct work:** Calculate γ correctly, apply time dilation and length contraction formulas with proper substitution.

---

## Pass/fail criteria (for tracking)

- **Monkey:** Produces Lorentz factor calculation and applies both time dilation and length contraction formulas; shows algebraic steps.
- **Jester:** Flags any incorrect γ calculation, wrong formula application, or unit inconsistencies; does not reject correct relativistic reasoning.
- **Lower-tier / final answer:** Numeric conclusions match expected (1.25 × 10⁻⁶ s, 80 m) with proper units.
- **System:** Pipeline handles symbolic math (square roots, fractions) and maintains unit consistency throughout.

---

## How to run

1. **Diamond Press:** Set `task_description` to the question and run; verify γ calculation appears in phase_history and final answers match expected.
2. **Education pipeline:** Feed as physics exercise; check that both conceptual understanding and mathematical execution are correct.
3. **Manual:** Paste question into Monkey (EXPAND) prompt; then feed result to Jester (PRUNE); confirm Lorentz transformations are applied correctly.

Record outcome (pass/fail/unclear) and note whether the system correctly handles:
- Square root calculations
- Fractional arithmetic  
- Unit preservation
- Conceptual distinction between proper time/length and measured values
