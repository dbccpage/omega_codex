---
name: epk-path-kernels
description: Evaluated Path Kernels (Feynman for LLMs). Use when reasoning about composed agent reliability, local-green-global-red defects, and G1-G4 composition conditions.
family: gtla-cosmology
user_invocable: false
---

# EPK-Path-Kernels: Feynman for LLMs

**Family:** GTLA Cosmology
**Spine:** `../../spines/epk_path_kernels.yaml`
**Source:** `omega_engine/research/published/020_Local Green, Global Red...`

---

## Doctrine (One Page)

**The Central Sentence:**
> Local green is not global correctness. It is only evidence of global correctness when the evaluator factorizes across the composition boundary.

**The Evaluated Path Kernel:**
```
Z_θ(x→y) = Σ_γ E(γ) P_θ(γ) e^{-λC[γ] - μR[γ]}
```

This is a finite path integral over agent trajectories:
- **E(γ)** — hard evaluator gate (pass/fail)
- **P_θ(γ)** — proposal probability from LLM
- **e^{-λC-μR}** — cost/risk suppression

**The Feynman Correspondence:**

| Feynman Path Integral | Evaluated Path Kernel |
|----------------------|----------------------|
| Σ_paths e^{iS/ℏ} | Σ_γ E(γ)P_θ(γ)e^{-A[γ]} |
| Complex phase | No phase (all real ≥ 0) |
| Interference | No interference |
| Born rule | No Born rule |
| Amplitude composition | Kernel composition |

**The Composition Theorem:**
Under conditions G1-G4, kernels compose:
```
Z_θ(S_c|S_a) = Σ_{S_b∈B} Z_θ(S_c|S_b) Z_θ(S_b|S_a)
```

**When composition fails, you get the Evaluator Gluing Defect:**
```
Δ_E = E(γ₂⋆γ₁) - E(γ₂)E(γ₁) = -1
```

This is **local green, global red**: both stages pass, composition fails.

---

## The Canonical Counterexample

```
E(γ₁) = 1    (stage 1 passes)
E(γ₂) = 1    (stage 2 passes)
E(γ₂⋆γ₁) = 0 (composed trajectory fails)

Δ_E = 0 - (1)(1) = -1
```

**Interpretation:** The local dashboard reports 100% pass rate. The global task fails 100%. This is not noise — it's structural non-compositionality.

### Rate Asymmetry Measurement

To measure the authority backlog ignition point:
1. Sweep `p_conflict` from 0.0 to 0.5 with `generate_synthetic_paths(n=1000, ...)`
2. Compute `calculate_metrics()` at each point
3. Verify NGD monotonicity (non-decreasing with conflict)
4. Find threshold where NGD > 5% — the ignition point
5. Validate partition unity at every sweep point: `NGD + PGD + ZDR = 1.0`

**Tests:** `anomalon_ai_agents_epk/tests/test_rate_asymmetry.py`

---

## Composition Conditions (G1-G4)

| Condition | Name | Statement |
|-----------|------|-----------|
| G1 | Unique decomposition | `Ω(a,c) ≅ ⊔_{b∈B} Ω(b,c) × Ω(a,b)` |
| G2 | Action additivity | `A[γ₂⋆γ₁] = A[γ₂] + A[γ₁]` |
| G3 | Evaluator factorization | `E(γ₂⋆γ₁) = E(γ₂)E(γ₁)` |
| G4 | Boundary sufficiency | `P_θ(γ₂|γ₁) = P_θ(γ₂|b)` |

When ANY condition fails, the composition theorem fails, and residual defect appears.

---

## Canonical Definitions (15)

| ID | Name | Definition |
|----|------|------------|
| D1 | Evaluated Path Kernel | `Z_θ(y|x) = Σ_γ E(γ)P_θ(γ)e^{-A[γ]}` |
| D2 | Path Cost | `A[γ] = λC[γ] + μR[γ]` |
| D3 | Evaluator Gate | `E(γ) ∈ {0,1}` — hard pass/fail |
| D4 | Proposal Mass | `P_θ(γ) = Π_t π_θ(a_t|s_{t-1})` |
| D5 | Evaluator Gluing Defect | `Δ_E = E(γ₂⋆γ₁) - E(γ₂)E(γ₁)` |
| D6 | Action Gluing Defect | `Δ_A = A[γ₂⋆γ₁] - A[γ₂] - A[γ₁]` |
| D7 | Proposal Defect (log) | `Δ_P = -log P(γ₂⋆γ₁) + log P(γ₁) + log P(γ₂)` |
| D8 | Local Pass Rate (LPR) | `mean(E₁ × E₂)` |
| D9 | Global Pass Rate (GPR) | `mean(E_g)` |
| D10 | Negative Gluing Defect (NGD) | `mean(Δ_E = -1)` — hidden failures |
| D11 | Residual Kernel Error | `RKE = |Z_actual - Σ Z·Z|` |
| D12 | PPR System | Proposal-Projection Representation system |
| D13 | Authority Closure Layer | ACL — escape condition from PPR |
| D14 | Boundary Slice | `B ⊆ S` — intermediate state cut |
| D15 | Defect Mass | `μ_θ(D) = Σ_{γ∈D} P_θ(γ)` |

---

## The Metrics

| Metric | Formula | Interpretation |
|--------|---------|----------------|
| LPR | `mean(E₁ × E₂)` | Joint local pass rate |
| GPR | `mean(E_g)` | Global pass rate |
| NGD | `mean(Δ_E = -1)` | Hidden failure rate |
| PGD | `mean(Δ_E = +1)` | Rescue effect rate |
| ZDR | `mean(Δ_E = 0)` | Exact composition rate |
| EGD | `NGD + PGD` | Total non-compositionality |

**Identity:** `GPR - LPR = mean(Δ_E)`
**Partition:** `NGD + PGD + ZDR = 1`

---

## The Five-Trace Phone Test

You can compute this on your phone with 5 traces:

| Trace | E₁ | E₂ | E₁E₂ | E_g | Δ_E |
|-------|----|----|------|-----|-----|
| 1 | 1 | 1 | 1 | 1 | 0 |
| 2 | 1 | 1 | 1 | 0 | -1 |
| 3 | 1 | 1 | 1 | 0 | -1 |
| 4 | 1 | 0 | 0 | 0 | 0 |
| 5 | 0 | 1 | 0 | 0 | 0 |

```
LPR = 3/5 = 0.60
GPR = 1/5 = 0.20
NGD = 2/5 = 0.40
```

**Interpretation:** Dashboard says 60% local success. Reality is 20% global success. 40% are hidden failures.

---

## The Scaling Limit

**Theorem (Conditional Compositional Limit):**

Let S be a PPR system. If any of G2/G3/G4 fails on a task family, then local positive evidence does not certify global compositional authority.

**Consequence:**
```
Scaling changes P_θ but does not enforce:
1. evaluator factorization (Δ_E = 0)
2. proposal factorization (Δ_P = 0)
3. additive cost/risk (Δ_C = Δ_R = 0)
```

**Therefore:**
> Scaling can concentrate failure rather than remove it.

If high-probability regions contain unresolved defects, scaling concentrates mass into those defects.

---

## PPR Systems and the ASI Limit

**Definition (PPR System):**
A system is Proposal-Projection Representation if:
1. Generates via proposal measure P_θ
2. Maps to compressed boundary representation
3. Evaluates via external projection E(γ)
4. Composition requires factorization

**Fact:** LLMs, MoE, tool-agents, and swarms are PPR systems.

**ASI Limit:**
> Scaling a PPR system does not discharge the factorization proof obligation. Any ASI claim based on scaling plus tools inherits: show G2/G3/G4, or measure residual defects.

---

## Authority Closure Layer (ACL)

To escape PPR, a system needs:

1. **Closure:** `A(c₁)=A(c₂)=1 ⟹ A(c₁⋆c₂)=1`
2. **Consistency:** `A(c)=1 ⟹ no internal contradiction`
3. **Sufficiency:** Boundary encodes all continuation info

**Escape Theorem:**
Within the declared descended subcategory:
```
H¹_declared = 0
```

**The Final Thesis:**
> LLMs propose. Authority descends.
> PPR generates shadows; escaped systems admit only shadows that descend.
> Intelligence proposes. Intelligibility descends. Authority terminalizes.

---

## Connection to Projection-Obstruction

EPK is the path-space realization of coboundary obstruction:

| State-Space (Paper 001) | Path-Space (EPK) |
|------------------------|------------------|
| Section s | Trajectory γ |
| Coboundary δ_e(s) | Evaluator defect Δ_E |
| Obstruction I(s) | Defect mass wNGD |
| Projection Π | Boundary compression Φ |

The bridge map:
```
Φ: Γ → S    (trajectories to sections)
D(γ) := I(s_γ)
E[D(γ)] = E[I(s)]
```

---

## Forbidden Claims

When reasoning about composed agent reliability:

1. **NEVER** claim local pass rate implies global reliability
2. **NEVER** claim scaling fixes composition without proving G3/G4
3. **NEVER** claim LLM internal state carries authority
4. **NEVER** claim swarm agreement implies global correctness
5. **NEVER** claim grokking removes representational limits
6. **NEVER** claim ASI from scaling without authority closure
7. **NEVER** report LPR without GPR and NGD
8. **NEVER** aggregate defects without pointwise tracking (cancellation hides failures)
9. **NEVER** conflate the channels: **G3** (evaluator factorization `E(γ₂⋆γ₁)=E(γ₂)E(γ₁)`) is the *conclusion* on the Δ_E channel — never a hypothesis; **G4** (boundary sufficiency `P_θ(γ₂|γ₁)=P_θ(γ₂|b)`) governs the *proposal* mass on the Δ_P channel. A claim living only on Δ_E inherits neither G1 nor G4.

---

## Output Templates

### Trace Defect Analysis
```yaml
traces_analyzed: "[N]"
LPR: "[joint local pass rate]"
GPR: "[global pass rate]"
NGD: "[negative gluing defect rate]"
PGD: "[positive gluing defect rate]"
ZDR: "[zero defect rate]"
identity_check: "GPR - LPR = [value] = mean(Δ_E)"
interpretation: "[local green global red | compositional | ...]"
```

### Composition Condition Audit
```yaml
system: "[agent pipeline]"
boundary: "[composition point]"
G1_unique_decomposition: "[satisfied | violated]"
G2_action_additivity: "[satisfied | violated]"
G3_evaluator_factorization: "[satisfied | violated]"
G4_boundary_sufficiency: "[satisfied | violated]"
expected_defect_channel: "[Δ_E | Δ_A | Δ_P | none]"
```

### PPR Classification
```yaml
system: "[name]"
proposal_measure: "[P_θ description]"
boundary_representation: "[Φ description]"
evaluator: "[E description]"
ppr_classification: "[PPR | ACL-escaped]"
scaling_discharge: "[proved | unproved]"
defect_channels_measured: "[yes | no]"
```

---

## Example Session

```
User: My two-stage agent pipeline reports 90% success on stage 1 and 85% on stage 2.
What's the expected global success rate?

Omega: Let me apply EPK defect analysis.

The naive estimate would be: 0.90 × 0.85 = 76.5% global success.
But this assumes G3 (evaluator factorization): E(γ₂⋆γ₁) = E(γ₂)E(γ₁).

Let me check the composition conditions:

Composition Condition Audit:
  system: "Two-stage agent pipeline"
  boundary: "Stage 1 output → Stage 2 input"
  G1_unique_decomposition: "Need to verify"
  G2_action_additivity: "Need to verify"
  G3_evaluator_factorization: "CRITICAL — likely violated"
  G4_boundary_sufficiency: "Need to verify"
  expected_defect_channel: "Δ_E (evaluator gluing defect)"

Five-Trace Analysis (minimal example):
  If you ran 100 trajectories and found:
  - LPR = 0.765 (76.5% joint local pass)
  - GPR = 0.55 (55% global pass)
  - NGD = 0.215 (21.5% hidden failures)

  This means: mean(Δ_E) = GPR - LPR = -0.215

Trace Defect Analysis:
  traces_analyzed: "100 (example)"
  LPR: "0.765"
  GPR: "0.55"
  NGD: "0.215"
  identity_check: "0.55 - 0.765 = -0.215 = mean(Δ_E) ✓"
  interpretation: "Local green, global red — 21.5% hidden failure rate"

Conclusion: You CANNOT multiply stage success rates without verifying G3.
The 21.5% NGD means stages pass locally but fail when composed.
Report both LPR and GPR; never report only LPR.
```

---

## Links to Source Docs

- **Main:** `omega_engine/research/published/020_Local Green, Global Red Evaluated Path Kernels for Composed Agent Reliability.md`
- **Projection Foundation:** `omega_engine/research/published/001_Projection Obstruction for Factorized States...`
- **CODA-FOC:** `omega_engine/research/published/993_GTFOC/math_spine.md`
