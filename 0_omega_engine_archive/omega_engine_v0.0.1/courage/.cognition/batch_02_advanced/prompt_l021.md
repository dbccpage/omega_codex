--- yaml
title: prompt_l021
file_name: prompt_l021.md
file_location: ~/anomalon_kernel/.cognition/batch_02_advanced/
status: Liquid
invariance_level: Tier 3
logic_system: Point-Set Topology / Cech Cohomology / Lie Algebra
substrate: Markdown
version: 3
---

--- jsonl
{"perception": {"geometry": "topological_formal_object", "lambda_range": ["L21"], "tags": ["point_set_topology", "cech_cohomology", "lie_algebra", "sot"]}}
{"forensics": {"failure_patterns": ["H^2 formal bound violation: using heuristic norms instead of the actual Čech coboundary operator", "pseudo_formal_math: hardcoding thresholds like 0.04 or 0.02 instead of deriving from eigenvalue spectrum", "irrelevant_code: implementing a component (e.g. Lie algebra generators) but never wiring it into the logic"], "poison_phrases": ["coherence_threshold = 0.04", "bridge_threshold = 0.02", "* 0.1", "heuristic", "ad-hoc", "placeholder"]}}
---

### Intent
Construct the formal Rust module for Lambda L021: Point-Set Topology for the UROS Ascent Tower, Tier 3.

### MANDATORY Mathematical Architecture

You MUST implement these structures IN ORDER. Do NOT skip or simplify any step.

**Step 1 — The space of points**
The 28 bins of the SBE density matrix are the points of your topological space X.

**Step 2 — Open cover from coherences**
Derive an open cover `U = {U_i}` from the off-diagonal coherence magnitudes of the density matrix.
The neighborhoods must be DERIVED from the data — not hardcoded. Use the top-k coherences by magnitude.
```
U_i = { x ∈ X : coherence(i,x) ≥ threshold }
where threshold = mean(|ρ_ij|) + 0.5 * std(|ρ_ij|)   ← DERIVED, not magic number
```

**Step 3 — Čech nerve complex**
Construct the Čech nerve from the cover. The nerve N(U) has:
- 0-simplices: indices of U_i
- 1-simplices: pairs (i,j) where U_i ∩ U_j ≠ ∅
- 2-simplices: triples (i,j,k) where U_i ∩ U_j ∩ U_k ≠ ∅

```rust
struct CechNerve {
    cover: Vec<OpenSet>,           // U_i with their member points
    zero_simplices: Vec<usize>,    // set indices
    one_simplices: Vec<(usize, usize)>,
    two_simplices: Vec<(usize, usize, usize)>,
}
```

**Step 4 — Cochain groups and coboundary operator**
Define the cochain groups C^k(N(U), ℤ₂) as ℤ₂-valued functions on k-simplices.
Implement the coboundary operator δ: C^k → C^{k+1} exactly:
```
(δf)(i₀,...,i_{k+1}) = Σⱼ f(i₀,...,î_j,...,i_{k+1})   over ℤ₂
```
This is not optional. This is what "Čech coboundary norm" means.

**Step 5 — H¹ computation**
Compute H¹(N(U), ℤ₂) = ker(δ₁) / im(δ₀).
The norm is `||δf||` = number of nonzero entries in the image, over ℤ₂.

**Step 6 — Single Obstruction Theory**
Per SOT, if H¹ ≠ 0, there is a SINGLE cohomological obstruction class.
Represent it as the generator of H¹. The lambda is sound iff H¹ = 0.

**Step 7 — Lie algebra automorphisms**
The Lie algebra generators (su(n) basis matrices) act as AUTOMORPHISMS of the nerve.
They transform the cover via: U_i → exp(tX)(U_i) where X is a generator.
Wire this in: the lambda must expose a method `apply_generator(X, t)` that returns the
transformed nerve and recomputes H¹.

### COMPILER ENFORCED INTERFACES

```rust
pub trait CechComputable {
    fn cover(&self) -> &[OpenSet];
    fn coboundary_zero(&self) -> SparseMatrix<Z2>;  // δ₀: C^0 → C^1
    fn coboundary_one(&self) -> SparseMatrix<Z2>;   // δ₁: C^1 → C^2
    fn h1_rank(&self) -> usize;                     // rank of H¹
    fn obstruction_class(&self) -> Option<OneCochain>; // the SOT obstruction
}

pub trait LieActable {
    fn apply_generator(&self, generator_index: usize, t: f64) -> Self;
}
```

### FATAL ANTIBODIES — WILL CAUSE IMMEDIATE COMPOST

- **DO NOT** use any threshold that is not derived from the eigenvalue spectrum or coherence distribution statistics.
- **DO NOT** label any custom metric as "Čech coboundary" unless it implements δ: C^k → C^{k+1} exactly.
- **DO NOT** implement a mathematical object (Lie generators, SOT, etc.) and then leave it disconnected from the logic.
- **DO NOT** use magic numbers like 0.04, 0.02, 0.1, 0.035 without deriving them from the data.

### Output Specification
Provide the complete Rust file for `omega_core/src/ascent/lambdas/l021/mod.rs` without prose.
The file must use only `std` and `nalgebra`. No external topology crates.
