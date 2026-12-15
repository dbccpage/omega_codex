# BOUNTY 012B: T-Duality Latch

**Status:** OPEN
**Domain:** String Theory, Topological Invariants, Omega Verdicts
**Depends On:** BOUNTY_012A (Worldsheet Functor)
**Blocks:** BOUNTY_012C (Green-Schwarz Cancellation)

## Problem Statement

The Sieve currently flags **structurally different but topologically equivalent** outputs as `Goo`. This is incorrect when T-duality applies.

**T-Duality**: A string propagating on a circle of radius $R$ is physically equivalent to a string on a circle of radius $\alpha'/R$ (where $\alpha'$ is the string tension).

In the Anomalon context:
- **Monkey** generates at $R \to \infty$ (maximum chaos, maximum expansion)
- **Sentinel** compresses at $R \to 0$ (maximum compression, maximum contraction)

If both yield the **same topological invariant**, they are T-dual. The Sieve must recognize this.

## Requirements

### 1. Topological Invariant Calculator

Implement a function that extracts the **T-duality invariant** from agent output:

```rust
fn t_duality_invariant(output: &AgentOutput) -> TopologicalInvariant {
    // Extract:
    // - Euler characteristic χ
    // - First Betti number b₁ (winding modes)
    // - Momentum quantum numbers (Kaluza-Klein modes)
    //
    // T-duality swaps winding ↔ momentum but preserves:
    // χ and the combined spectrum n² + w²R²/α' ↔ n²R²/α' + w²
}
```

### 2. Structural Equivalence Checker

```python
# In meta_10_rules.py
def check_t_duality_equivalence(
    monkey_state: Dict[str, Any],
    sentinel_state: Dict[str, Any]
) -> bool:
    """
    Returns True if:
    - Euler characteristics match
    - Betti numbers are preserved under winding↔momentum swap
    - Combined KK + winding spectrum is identical
    """
```

### 3. New Verdict: SovereignMirror

When T-duality equivalence is detected:

```rust
// In sieve.rs
if t_duality_invariant(&monkey_output) == t_duality_invariant(&sentinel_output) {
    return OmegaVerdict::SovereignMirror;  // NOT Goo
}
```

The `SovereignMirror` verdict indicates:
- The two paths are **physically equivalent**
- Neither is "more correct" — they are mirror images
- The system has discovered a **duality** in the solution space

## Acceptance Criteria

- [ ] `TopologicalInvariant` struct with `euler_char`, `betti_1`, `momentum_spectrum`, `winding_spectrum`
- [ ] `t_duality_invariant(output: &AgentOutput) -> TopologicalInvariant`
- [ ] `check_t_duality_equivalence()` in Python using real invariants (not string containment)
- [ ] Sieve integration: T-dual outputs → `SovereignMirror`
- [ ] Tests: Monkey(R→∞) and Sentinel(R→0) on same problem yield `SovereignMirror`

## Files to Modify

- `anomalon_kernel/omega_core/src/prompt/sieve.rs` (invariant extraction + verdict logic)
- `anomalon_kernel/domain/rules/meta_10_rules.py` (Python equivalence checker)
- `anomalon_kernel/omega_core/src/catkit/anomalon.rs` (`SovereignMirror` verdict — already exists)

## Mathematical Foundation

T-duality exchanges:
- Circle radius: $R \leftrightarrow \alpha'/R$
- Momentum modes: $n \leftrightarrow w$ (winding number)
- Left/right movers: $p_L \leftrightarrow p_L$, $p_R \leftrightarrow -p_R$

Invariant under T-duality:
- Mass spectrum: $M^2 = \frac{n^2}{R^2} + \frac{w^2 R^2}{\alpha'^2} + \frac{2}{\alpha'}(N + \tilde{N} - 2)$
- Partition function: $Z(R) = Z(\alpha'/R)$

## References

- Polchinski, "String Theory Vol. 1" Ch. 8
- Giveon, Porrati, Rabinovici, "Target Space Duality in String Theory" (1994)
