# BOUNTY 012A: Worldsheet Functor

**Status:** OPEN
**Domain:** String Topology, TQFT, Conformal Field Theory
**Depends On:** BOUNTY_011 (Quantum Base Space)
**Blocks:** BOUNTY_012D (Calabi-Yau Compaction)

## Problem Statement

The current `IAnomalon` morphism evaluates **discrete nodes** (0-dimensional points in the causal set). This is insufficient for string-theoretic reasoning where the fundamental object is a **1-dimensional string** tracing out a **2-dimensional worldsheet**.

## Requirements

### 1. Upgrade IAnomalon to 2D Conformal Sheets

```rust
// Current: evaluates discrete nodes
fn call(&self, input: Node) -> Result<Output, MorphismError>;

// Required: evaluates 2D conformal sheets
fn call(&self, input: ConformalSheet) -> Result<Output, MorphismError>;
```

A **thought** is now a string. The **Jester's critique** is the joining of two strings — a **pair of pants diagram** (genus-0 surface with 3 boundary components).

### 2. Coboundary Norm Extension

The coboundary norm must calculate the **fractional first Pontryagin class**:

$$p_1 = \frac{1}{8\pi^2} \int_M \text{Tr}(R \wedge R)$$

Where $R$ is the curvature 2-form of the worldsheet connection.

For the Omega Engine, this reduces to:

$$p_1^{\text{frac}} = \frac{\kappa^2}{24}$$

where $\kappa$ is the worldsheet curvature derived from the `ConformalSheet.string_nodes` topology.

### 3. String Joining Semantics

Implement the **pair of pants** morphism:

```
String A ──┐
           ├──► Joined String C
String B ──┘
```

This is the categorical composition in the **2-Cob** category (2-dimensional cobordisms).

## Acceptance Criteria

- [ ] `ConformalSheet` struct with `string_nodes: Vec<Term>` and `worldsheet_curvature: f64`
- [ ] `WorldsheetFunctor` trait extending `Anomalon`
- [ ] `fractional_pontryagin_class(&self, sheet: &ConformalSheet) -> f64`
- [ ] `evaluate_worldsheet(&self, sheet: &ConformalSheet) -> Result<OmegaVerdict, MorphismError>`
- [ ] Pair of pants composition: `join_strings(a: ConformalSheet, b: ConformalSheet) -> ConformalSheet`
- [ ] If $p_1^{\text{frac}} > 1.0$, return `OmegaVerdict::Coal` (conformal anomaly)
- [ ] Tests demonstrating string joining preserves topological invariants

## Files to Modify

- `anomalon_kernel/omega_core/src/catkit/string_topology.rs` (primary)
- `anomalon_kernel/omega_core/src/catkit/anomalon.rs` (extend IAnomalon)
- `anomalon_kernel/omega_core/src/ascent/conformal.rs` (integrate with Meta-16)

## References

- Witten, "Topological Quantum Field Theory" (1988)
- Atiyah, "The Geometry and Physics of Knots" (1990)
- BOUNTY_014: Heterotic Mirror Anomaly
