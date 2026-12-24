# THE BOUNTY: Kill the Per-Bond Correlation Density Bound

**Status:** OPEN (ADVERSARIAL)
**Bounty ID:** BOUNTY_007_DENSITY_COUNTEREXAMPLE
**Domain:** Quantum Many-Body Theory, Entanglement Dynamics, DSA Theorem
**Problem:** ANA000000003 (FSP Phase 009)
**Mode:** RED TEAM — Try to DESTROY the claim

## The Claim Under Attack

Paper 2d v1.1 claims:

> **Lemma (Per-Bond Correlation Density).**
> For local finite-range Hamiltonians with nontrivial interactions and generic product initial states:
> ```
> C(t) := (1/|E|) Σ_e ‖ρ_e(t) - ρ_x(t) ⊗ ρ_y(t)‖₁ ≥ c(1 - e^{-γt})
> ```
> where c, γ > 0 are independent of system size N.

**YOUR MISSION:** Find a counterexample that kills this claim, or prove no such counterexample exists.

## Attack Vectors

### Attack 1: Weak Coupling Limit

Consider:
```
H_N = H_0 + ε_N Σ_{⟨i,j⟩} h_{ij}
```

If ε_N → 0 as N → ∞, per-bond correlation → 0.

**Question:** Can you construct a family where:
- Local norm bounds remain fixed: ‖h_{ij}‖ ≤ J
- But effective interaction strength vanishes with N?
- While maintaining a spectral gap?

**The dodge:** Paper 2d assumes "nontrivial interactions" — but is this assumption stated precisely enough to exclude all weak-coupling limits?

### Attack 2: Fine-Tuned Initial States

If the initial product state is an eigenstate of H:
```
H|ψ_0⟩ = E|ψ_0⟩  where |ψ_0⟩ = ⊗_x |φ_x⟩
```

Then no entanglement is generated: ρ(t) = ρ(0).

**Question:** Can you find a family of Hamiltonians where:
- The "generic" initial states become measure-zero as N → ∞?
- Almost all product states are fine-tuned?

**The target:** Prove that for typical Hamiltonians, the non-fine-tuned condition is robust.

### Attack 3: Long-Range Order Suppression

In some phases, local correlations are suppressed:
- Topological phases have no local order parameter
- Many-body localized systems have suppressed thermalization

**Question:** Can MBL or topological systems evade the density bound?

**Consideration:** The lemma starts from PRODUCT states. Even MBL systems generate entanglement from product states — they just don't thermalize. Does local correlation still grow?

### Attack 4: Boundary Condition Pathology

For periodic vs open boundary conditions, edge effects scale differently.

**Question:** Can you construct a sequence of boundary conditions where:
- The bulk contributes O(N) edges
- But boundary effects suppress correlation on O(N) edges
- Net density → 0?

### Attack 5: Dimension-Dependent Constants

The constants c, γ depend on:
- Local dimension d
- Interaction strength J
- Spectral gap Δ

**Question:** Can you construct a family where:
- d, J, Δ are "fixed" in some sense
- But c(d, J, Δ) → 0 via a hidden N-dependence?

For example: if the spectral gap Δ_N → 0 as N → ∞ (critical point), does γ → 0?

### Attack 6: Dissipative Suppression

Under Lindbladian evolution (not just unitary):
```
dρ/dt = -i[H, ρ] + Σ_α γ_α (L_α ρ L_α† - ½{L_α†L_α, ρ})
```

Dissipation can suppress correlations.

**Question:** Can dissipative dynamics keep C(t) = 0 even with nontrivial H?

**The key:** If L_α are local and strong enough, they might kill correlations faster than H generates them.

### Attack 7: Higher-Dimensional Suppression

In d > 1 dimensions, entanglement can spread in many directions.

**Question:** Does the per-bond density decrease with coordination number z?

If C(t) ~ 1/z, then high-dimensional lattices could suppress the density to zero as z → ∞.

## Success Criteria

### To KILL the lemma:

Construct an explicit family {H_N, |ψ_N⟩} such that:
1. Each H_N is local, finite-range, with ‖h_e‖ ≤ J (fixed)
2. Each |ψ_N⟩ is a product state
3. C(t) → 0 as N → ∞ for some fixed t > 0

**OR:**

Prove that the constants c, γ must depend on N in a way that makes the bound vacuous.

### To SAVE the lemma:

Prove that for ANY family satisfying:
- Bounded-degree graph
- Uniform interaction strength J_0 ≤ ‖h_e‖ ≤ J
- Generic product initial state (measure-theoretic sense)

The density bound holds with c, γ depending only on J_0, J, d, Δ.

## What We Already Know

### The TFIM Calculation (Small-Time)

For |ψ(t)⟩ = |+⟩^⊗N + iJt Σ_k Z_k Z_{k+1}|+⟩^⊗N:
```
C_e(t) = 2Jt + O(t²)  per bond
C(t) = 2Jt + O(t²)    density
```

This is O(t), independent of N. The lemma survives here.

### The Geometric Compression (Global Trace Norm)

Distance to closest product state: O(t√N) — sub-extensive.
This killed the Θ(N) claim but NOT the density claim.

### Lieb-Robinson Bounds

Information spreads at finite velocity v_LR.
Distant bonds generate correlations independently.
This supports additivity without cancellation.

## The Real Question

**Is there a pathological regime where local Hamiltonian evolution from a product state generates ZERO per-bond correlation density?**

If YES: The lemma needs stronger assumptions.
If NO: The lemma is robust.

## Deliverables

1. **Counterexample** (if found): Explicit construction with proof that C(t) → 0.
2. **No-Go Theorem** (if no counterexample): Proof that the density bound is robust under stated assumptions.
3. **Assumption Refinement**: Precise statement of what "nontrivial interactions" and "generic initial state" must mean.

## Connection to DSA Program

If the density bound survives:
- Paper 2d v1.1 is load-bearing
- DSA obstruction is quantitative
- Mean-field vs CPTP gap is permanent

If the density bound falls:
- Need even weaker formulation
- Or DSA obstruction is only qualitative
- Scaling program may be fundamentally limited

---

**This is adversarial research. The goal is to BREAK the claim. If it survives, it's hardened.**

---

*"If you want to kill the king, you must not miss." — Try to kill the lemma.*
