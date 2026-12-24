# Rational Lorentz interval and clock histories

In one spatial dimension with `c = 1`, let
`s²(t, x) = t² − x²` for a displacement `(t, x)`. The Lean proof
uses the constructive rational quotient already used for finite clock
comparison. For rational coefficients `a` and `b`, the map
`(t, x) ↦ (at − bx, ax − bt)` multiplies the squared interval by
`a² − b²`. When that factor is one, the map preserves the interval for
every rational displacement. The second theorem instantiates this with
`a = 5/4` and `b = 3/4` and checks the exact formula
`((5t − 3x)/4, (5x − 3t)/4)`. Both theorems use only `propext` and
`Quot.sound`. [Lean proof](../../../fm/lean/Math/WitnessedDifference/RationalLorentzBoost.lean)

The Rust check covers 169 exact rational displacements and checks the specific
transformation `(0, 4) ↦ (−3, 5)`, with squared interval `−16`. The
elapsed-time check uses the declared ideal clock law from the finite clock
comparison. Each future timelike leg contributes the positive rational root
of its squared interval, and the history adds those durations. It checks each
root by squaring and checks that the leg advances in coordinate time in both
frames. The endpoints are `(0, 0)` and `(10, 0)` and the detour passes
through `(5, 3)`.

| History | Elapsed time in the original frame | Elapsed time in the boosted frame |
| --- | ---: | ---: |
| Direct | 10 | 10 |
| Through the intermediate event | 4 + 4 = 8 | 4 + 4 = 8 |

The physical inputs are a calibrated Lorentzian interval and the ideal clock
law. The example uses legs with positive rational roots. Extending it to
arbitrary rational timelike legs would require a representation for roots
that are irrational or a restriction on the admitted legs.
[Finite clock comparison](../06_wdp/clock_comparison/README.md)
· [Rust checks](../../../code/rust/tests/rational_lorentz_boost.rs)

```powershell
lake build WitnessedDifference.FiniteHermitianization
lake env lean fm/lean/Math/WitnessedDifference/RationalLorentzBoost.lean
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test rational_lorentz_boost
```
