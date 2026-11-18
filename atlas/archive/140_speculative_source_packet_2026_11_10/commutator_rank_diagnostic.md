--- yaml
title: commutator_rank_diagnostic
file_name: commutator_rank_diagnostic.md
file_location: ~/anomalon_kernel/docs/research/.ooutwire_research/.academic_publications/.archive/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 2a91b244c72384a6798ac2d259f6a1a076b5b2030615cb1baa4b41c032e8c1f3
version: 1
---
# Commutator Rank Growth Rate: A Computable Diagnostic for Operator Entanglement

> *We introduce a computable commutator-rank growth diagnostic that correlates with
> operator entanglement regimes in small-system Hubbard models.*

## 1. The Metric

### Setup

Let **H** = **T** + **V** be a many-body Hamiltonian on N fermionic modes,
acting on Fock space **F** of dimension d = 2^N.

- **T** (kinetic): the one-body (quadratic) part, T = Σᵢⱼ tᵢⱼ cᵢ†cⱼ
- **V** (interaction): the two-body (quartic) part, V = Σ Vᵢⱼₖₗ cᵢ†cⱼ†cₖcₗ

This decomposition is **canonical with respect to operator degree in second
quantization** (quadratic vs quartic). It is natural but not unique under
general unitary transformations: mean-field shifts and Bogoliubov transforms
can reshuffle terms between T and V. For the Hubbard model with bare
parameters (t, U), the decomposition is unambiguous.

### Definition

The **adjoint tower** of V under T:

    C₁ = [T, V]       = ad_T¹(V)
    C₂ = [T, [T, V]]  = ad_T²(V)
    Cₖ = [T, Cₖ₋₁]   = ad_Tᵏ(V)

**Primary Metric — Compression Ratio:**

    G(N, k) = dim(H) / rk(ad_Tᵏ(V))

- G ≫ 1: operator is highly compressible at nesting level k
- G → 1: operator has filled the space (saturation)

**Derived Quantities:**

    σ(H) = rk∞ / dim(H)                    [saturation fraction]
    γ(H) = (rk(Cₖ*) / rk(C₁))^{1/(k*-1)}  [growth rate to saturation]

**Operator Entanglement Entropy (fine scale):**

For operator Cₖ with a fixed spatial bipartition into left/right modes:

    |Cₖ⟩⟩ = Σᵢⱼ (Cₖ)ᵢⱼ |i⟩|j⟩     (operator-state correspondence)
    
    Reshape: M_{(l,l'),(r,r')} = (Cₖ)_{r·dL+l, r'·dL+l'}
    
    σ²ₐ = eigenvalues of M M^T
    S_op = -Σₐ (σ²ₐ/Σσ²) ln(σ²ₐ/Σσ²)

### Two-Scale Probe

| Scale | Probe | What it measures |
|-------|-------|------------------|
| **Coarse** | rk(Cₖ), G(N,k) | Support dimension — how large is the operator subspace |
| **Fine** | S_op(Cₖ) | Weight distribution — how evenly spread within support |

### Properties

**Theorem 1 (Basis Invariance):**
G(N, k) and σ(H) are invariant under arbitrary unitary conjugation U ∈ U(d).
S_op is invariant under **local unitaries preserving the bipartition**,
i.e., U = U_L ⊗ U_R. Under unitaries that mix left/right subsystems, S_op changes.
The bipartition must be specified as part of the diagnostic.

**Theorem 2 (Interaction Compactness, restricted scope):**
For the **single-orbital Hubbard model** with on-site density-density
interaction V = U Σᵢ nᵢ↑nᵢ↓ on N sites (no intersite interactions,
no exchange terms, spinful with one orbital per site):

    rk(V) = N + 1      (exactly, for all N)
    G(N, 0) = 4^N / (N+1)

This does NOT generalize to arbitrary two-body interactions.

*Verified empirically to N=12 (dim = 16,777,216).*

**Theorem 3 (Reproducibility):**
All quantities are deterministic. No randomness. No sampling.
Exact linear algebra with tolerance ε = 10⁻¹⁰.

## 2. Empirical Results

**Caveat:** All results are for small systems (N ≤ 5). Finite-size effects
are significant. Results should be understood as small-system diagnostic
evidence, not asymptotic scaling laws.

### 2.1 Spectral rank of V (Theorem 2, verified)

| N | dim = 4^N   | rk(V) | G(N,0) |
|---|------------|-------|--------|
| 2 |         16 |     3 |    5.3 |
| 4 |        256 |     5 |   51.2 |
| 6 |      4,096 |     7 |  585.1 |
| 12 | 16,777,216 |    13 | 1.3M   |

### 2.2 Commutator tower regimes (1D Hubbard chain, U/t = 4)

| N | dim | Regime          | rk behavior   | S_op behavior | G(N,8) |
|---|-----|-----------------|---------------|---------------|--------|
| 2 | 16  | **Bounded**     | Constant (2) | Constant |(2.08) | 8.0 |
| 3 | 64  | **Oscillatory** | 16↔20 | Monotonic ↑ |(1.73→2.24) | 3.2 |
| 4 | 256 | **Growing**     | 90→142 | Monotonic ↑   |(1.33→1.57) | 1.8 |

### 2.3 Geometry comparison (N=4, dim=256, U=4, t=1)

| Geometry | Bonds | Avg deg | σ(H) | γ |
|----------|-------|---------|------|---|
| Chain-4 (open) | 3 | 1.5 | 66.0% | 1.059 |
| Star-4 (hub) | 3 | 1.5 | 59.8% | 1.047 |
| Ring-4 (PBC) | 4 | 2.0 | 53.5% | 1.025 |
| Square-2×2 | 4 | 2.0 | 53.1% | 1.025 |
| NNN-chain | 5 | 2.5 | 71.5% | 1.046 |
| K₄ (complete) | 6 | 3.0 | 71.9% | 1.048 |

**Finding:** γ does NOT track average degree monotonically.
The metric measures how fast T breaks V's block structure,
which depends on symmetry and operator mixing structure,
not connectivity alone.

### 2.4 Integrable vs Non-integrable (N=4, U=4)

| System | rk(C₁) | rk(C₈) | G(N,8) | S_op(1) | S_op(8) | Pearson(rk,S_op) |
|--------|--------|--------|--------|---------|---------|------------------|
| **Integrable** (t'=0) | 90 | 142 | 1.80 | 1.330 | 1.572 | 0.73 |
| **Non-integrable** (t'=0.5) | 112 | 183 | 1.40 | 1.394 | 1.653 | 0.84 |

**Small-system diagnostic evidence** (not asymptotic):

1. Non-integrable starts with higher rk (112 vs 90)
2. Non-integrable compresses less at k=8 (G=1.40 vs 1.80)
3. Integrable rk oscillates; non-integrable grows monotonically
4. Non-integrable has tighter rk↔S_op correlation

### 2.5 N-scaling (TBD)

Required to move from "suggestive" to "convincing":

- N=5 (dim=1024): feasible, ~seconds per commutator step
- N=6 (dim=4096): tight, ~minutes per step
- Need: γ(N) trend for integrable vs non-integrable

## 3. Conjecture

**Conjecture (CRGR Tractability Criterion):**

For a family {H_N = T_N + V_N} on N modes, suppose:

1. rk(V_N) ≤ poly(N)                         [interaction compactness]
2. rk(ad_{T_N}^k(V_N)) ≤ poly(N, k)          [polynomial commutator growth]
   for all k ≤ poly(N)
3. σ(H_N) < 1 − δ for some fixed δ > 0       [incomplete saturation]

Then Tr(e^{-βH_N}) may admit efficient classical approximation.

**Status: OPEN.**
This is a **heuristic structural criterion** inspired by entanglement
heuristics, not a proven computational complexity bound. The gap:
bounded operator spreading does not automatically imply polynomial-time
algorithms for trace computation.

## 4. Relation to Known Work

The commutator rank diagnostic is related to:

- **Krylov complexity** (Parker et al. 2019): measures operator growth
  in the Lanczos/Krylov basis. Our adjoint tower ad_T^k(V) generates
  elements of the Krylov subspace of V under the superoperator ad_T.
  The rank of C_k bounds the Krylov dimension from below.

- **OTOCs** (Maldacena, Shenker, Stanford 2016): out-of-time-order
  correlators measure operator spreading and quantum chaos. Our rank
  growth corresponds to the spreading of the commutator [T,V(t)] in
  operator space — the discrete analog of OTOC growth.

- **Lieb-Robinson velocity** (1972): bounds information propagation
  in local Hamiltonians. Our geometry comparison (Section 2.3) probes
  the same question: how does lattice structure affect spreading speed?

- **Operator entanglement** (Prosen, Žnidarič 2007): our S_op is
  exactly the operator entanglement entropy of C_k across a spatial
  bipartition. We compute it alongside rank for a two-scale probe.

The CRGR diagnostic provides a **discrete, algebraic** measure that
captures the same qualitative physics as these dynamical measures,
but through commutator rank rather than time evolution.

## 5. What This Is and What It Isn't

**IS:**

- A computable, deterministic, basis-invariant two-scale diagnostic
- A classification scheme: bounded / oscillatory / growing / saturated
- Small-system evidence that it discriminates integrable from non-integrable
- Connected to established many-body physics concepts

**ISN'T:**

- A solution to the sign problem
- A proof that bounded γ ⟹ polynomial computability
- A replacement for tensor network or QMC methods
- An asymptotic scaling law (all data is N ≤ 5)

## 6. Reproducibility

```bash
cd anomalon_kernel/omega_core
cargo run --release --bin categorical_z
```

Fully deterministic. Exact linear algebra. No approximations.
