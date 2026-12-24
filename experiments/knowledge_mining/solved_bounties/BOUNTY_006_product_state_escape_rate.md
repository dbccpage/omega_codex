# THE BOUNTY: Product-State Manifold Escape Rate

**Status:** OPEN
**Bounty ID:** BOUNTY_006_PRODUCT_STATE_ESCAPE
**Domain:** Quantum Information Theory, DSA Theorem, Entanglement Dynamics, Lieb-Robinson Bounds
**Problem:** ANA000000003 (FSP Phase 009)

## The Setup

The DSA Theorem (Paper 1, v10.4) establishes that mean-field dynamics cannot arise as marginals of global CPTP evolution because the product-state projection is nonlinear. The obstruction is **non-invariance of the separable manifold M_sep under CPTP dynamics**.

The naive scaling conjecture was:

> dist(ρ(t), M_sep) ≥ c·N for local Hamiltonians

This was **KILLED** by a 1D TFIM calculation (red-team session 2026-02-21):

| Quantity | Scaling | Notes |
|----------|---------|-------|
| Distance to INITIAL product | O(tN) | Extensive but meaningless |
| Distance to CLOSEST pure product | **O(t√N)** | Sub-extensive! |
| Per-bond correlation | O(t) | Local, additive |

The closest product state **tracks the evolution**, compressing the global trace-norm deviation.

## The Corrected Claim (The Target)

**Lemma (Per-Bond Correlation Density).**

For local finite-range Hamiltonians H on a graph G = (V, E) with:
- Interaction range R < ∞
- Spectral gap Δ > 0
- Bounded local interaction strength ‖h_e‖ ≤ J

Starting from product state ρ(0) = ⊗_x ρ_x(0), the per-bond correlation density satisfies:

```
C(t) := (1/|E|) Σ_{e=(x,y) ∈ E} ‖ρ_{xy}(t) - ρ_x(t) ⊗ ρ_y(t)‖₁ ≥ c(1 - e^{-γt})
```

where c, γ > 0 depend on J, Δ, R but NOT on |V| or |E|.

**Interpretation:** The *density* of correlations is positive and bounded away from zero, independent of system size.

## What Must Be Proven

### Part A: Small-Time Asymptotics (O(t) per bond)

For small t, perturbation theory gives:
```
ρ_{xy}(t) - ρ_x(t) ⊗ ρ_y(t) = it[h_{xy}, ρ_x ⊗ ρ_y] + O(t²)
```

Show that generically ‖[h_{xy}, ρ_x ⊗ ρ_y]‖₁ ≥ c_0 > 0 for non-trivial interactions.

**Key subtlety:** The correction to single-site RDMs is O(t²), not O(t). Verify this.

### Part B: Non-Cancellation (Locality Argument)

Different bonds generate correlations independently to leading order. Use Lieb-Robinson bounds to show:

```
Σ_{e ∈ E} ‖correlation at e‖ ≥ |E| · c_1 · f(t)
```

where f(t) is the single-bond correlation growth, without cancellation terms.

### Part C: Saturation Bound

For long times, correlations saturate at the thermal/equilibrium value:

```
lim_{t→∞} C(t) = C_∞(β, J) > 0
```

for any β < ∞. The gapped ground state has area-law entanglement, but FINITE entanglement per bond.

### Part D: Why Trace Norm Fails Globally

Explain mathematically why:
- Per-bond trace norm: O(t) ✓
- Global trace norm to M_sep: O(t√N) ✗

The mechanism: coherent superposition of N orthogonal flip states allows the closest product state to absorb the dominant component, compressing the distance.

## Alternative Formulations (Equally Acceptable)

### Hilbert-Schmidt Density

```
(1/|E|) Σ_e ‖ρ_{xy}(t) - ρ_x(t) ⊗ ρ_y(t)‖_2² ≥ c(1 - e^{-γt})
```

Stronger (HS ≤ trace norm) but still local and additive.

### Relative Entropy Density

```
(1/N) inf_{σ ∈ M_sep} S(ρ(t) ‖ σ) ≥ c(1 - e^{-γt})
```

Most robust — relative entropy is additive over tensor products. But computing inf over M_sep is hard.

### Correlation Energy Density

```
(1/|E|) Σ_e |Tr(h_e · ρ_{xy}(t)) - Tr(h_e · ρ_x(t) ⊗ ρ_y(t))| ≥ c(1 - e^{-γt})
```

Physically meaningful: measures the energy in correlations, not marginals.

## What This Proves for DSA

The DSA obstruction is:

> Product-state ansatz (mean-field) is NOT invariant under CPTP dynamics.

The per-bond correlation density makes this quantitative:

- **For any N:** Starting from M_sep, CPTP evolution generates O(1) correlation density per bond.
- **Mean-field stays on M_sep:** The projection Π(ρ(t)) has zero correlation by construction.
- **The gap is permanent:** Δ_dyn(t) = C(t) > 0 is the dynamical DSA obstruction.

This is sufficient for the DSA program. Global Θ(N) scaling was psychological artifact, not mathematical necessity.

## Architectural Acceptance Criteria

To claim this bounty:

1. **Rigorous Proof:** Prove the per-bond correlation density lemma with explicit constants c, γ.
2. **TFIM Verification:** Compute C(t) exactly for 1D TFIM with N = 4, 8, 16 sites and verify the density bound numerically.
3. **Counterexample Classification:** Identify any Hamiltonians where C(t) = 0 (trivial interactions) vs C(t) > 0 (nontrivial).
4. **Paper 2d Update:** Integrate the corrected lemma into `002d_product_state_escape_rate.md`.

## Connection to Phase 009 Attacks

| Attack | Connection |
|--------|------------|
| Attack 7 (Grothendieck) | Correlation density is functorial under pullback |
| Attack 8 (Z₂ Dynamics) | Does Z₂ sign structure affect C(t)? |
| DSA Theorem (v10.4) | C(t) > 0 is the quantitative DSA obstruction |
| Paper 2c (Dynamics) | C(t) lives in C⁰ — flows continuously under evolution |

## Key References

- Lieb, E.H. & Robinson, D.W. (1972). "The finite group velocity of quantum spin systems."
- Hastings, M.B. (2004). "Lieb-Schultz-Mattis in higher dimensions."
- Brandao, F.G.S.L. & Horodecki, M. (2013). "Entanglement area law from specific heat capacity."
- Eisert, J., Cramer, M. & Plenio, M.B. (2010). "Colloquium: Area laws for the entanglement entropy."

## The Kill Shot from Red Team

The original Θ(N) trace-norm claim was killed by:

```
|ψ(t)⟩ = |+⟩^⊗N + iJt Σ_k Z_k Z_{k+1}|+⟩^⊗N + O(t²)
```

For this state:
- |⟨+|^⊗N|ψ(t)⟩|² ≈ 1 - NJ²t²
- Distance to closest pure product: 2Jt√N (sub-extensive)
- Per-bond correlation: 2Jt (extensive in density)

The geometric compression of trace norm does NOT affect per-bond local correlations.

This is the right terrain for the DSA scaling program.

---

**Bounty value:** Closes the ontological fork in Paper 2d and makes DSA quantitatively precise.
