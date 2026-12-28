# Paper 2: Magic Gap of Fermion-to-Qubit Encodings

**Status:** PARKED — Needs more MC samples, BK encoding, and rigorous bound  
**Problem ID:** ANA000000003  
**Date:** 2026-02-18  

## Thesis

The stabilizer entropy gap (magic gap) ΔM quantifies the resource cost of
embedding fermions into qubits. We compute ΔM for the Jordan-Wigner encoding
at half-filling and connect it to the Z₂ frustration index.

**Corrected conjecture:** The frustration index is a *qualitative* (binary)
bound on ΔM, not a quantitative floor. If frustration > 0, no encoding
achieves ΔM ≤ 0.

## Key Results

### 1. JW Half-Filling Magic Gap

| System | d_sub / d_total | ΔM (numerical) | Status |
|--------|----------------|----------------|--------|
| 2 fermions → 2 qubits | 2/4 = 50% | 0.000 | NEUTRAL |
| 4 fermions → 4 qubits | 6/16 = 37.5% | -0.008 ± 0.07 | NEGATIVE |
| 6 fermions → 6 qubits | 20/64 = 31.3% | +0.014 | POSITIVE |

### 2. [[4,2,2]] Code Comparison

From Cepollaro et al. (arXiv:2512.23013):

- Qubit intrinsic: ΔM = 0 (exact)
- Qudit intrinsic: ΔM = -2/35 ≈ -0.057 (exact, negative!)
- Our MC reproduces both within error bars

### 3. The Corrected Statement

The original conjecture "frustration index lower-bounds ΔM" is **wrong** as
a quantitative bound. The magic gap depends on the *encoding*, while
frustration depends on the *lattice*. They live in different spaces.

The correct statement:
> If H¹(G, Z₂) ≠ 0 (frustration > 0), then no fermion-to-qubit encoding
> eliminates the sign problem. The magic gap may be positive or negative
> depending on the encoding, but the sign problem persists.

## What's Needed Before Publishing

1. **More MC samples** — 30 samples gives std ~0.07, need 500+ for convergence
2. **Bravyi-Kitaev encoding** — compare magic gap across encodings
3. **Rigorous proof** of the qualitative bound (frustration > 0 → sign problem
   persists regardless of encoding)
4. **Larger systems** — 8, 10, 12 fermions (needs Rust engine, Python is too slow)
5. **Connection to Lefschetz thimble** — does complex contour deformation
   change the magic gap? (see `omega_core/src/engines/lefschetz_thimble.rs`)

## Open Questions

- Does the magic gap have a phase transition at some critical encoding parameter?
- Can we find an encoding that achieves ΔM < 0 on a frustrated lattice?
  (Would not solve the sign problem but would reduce simulation cost.)
- What's the relationship between ΔM and the Rényi-2 stabilizer entropy
  vs the linear stabilizer entropy?

## Code

- `omega_core/src/engines/magic_gap.rs` → Rust SE engine (SIMD + Rayon)
  - `qubit_se()` — n-qubit stabilizer entropy
  - `embed_jw_half()` — JW half-filling projector
  - `mc_magic_gap_jw()` — Monte Carlo magic gap
  - `compute_sign_magic_bridge()` — full bridge diagnostic
- `legacy_python_catkit/magic_gap.py` → Python prototype
- `testing/sign_magic_diagnostic.py` → Rust/Python dual-mode diagnostic

## References

- Cepollaro, Leone, Oliviero, Hamma, "Stabilizer Entropy of Subspaces,"
  arXiv:2512.23013
- Leone, Oliviero, Hamma, "Stabilizer Rényi Entropy," PRL 128, 050402 (2022)
- Howard & Campbell, "Application of a Resource Theory for Magic States,"
  PRL 118, 090501 (2017)
