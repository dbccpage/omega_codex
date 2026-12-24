# DER-12600 · Rational boosts form a group, labelled by the Doppler factor

Milestone 6 (special relativity: maps that keep the cone), sub-derivation 1. Plan:
[top_ten_milestones.md](../../08_spine/milestones/top_ten_milestones.md#milestone-6-special-relativity-maps-that-keep-the-cone).

## Statement

DER-9708 shows that a rational boost `(t, x) ↦ (at − bx, ax − bt)` with `a² − b² = 1` keeps
`t² − x²`. Here the boosts themselves are the object.

1. Applying `(c, d)` and then `(a, b)` is the boost `(ac + bd, ad + bc)`. The factor
   `a² − b²` multiplies, so normalized pairs are closed. Composition is commutative and
   associative, `(1, 0)` is the identity, and `(a, −b)` undoes `(a, b)`.
2. The Doppler factor `k = a + b` multiplies under composition. For a normalized pair
   `k(a − b) = 1`, so `k ≠ 0` and `a − b = 1/k`.
3. Every nonzero rational `k` gives exactly one normalized pair,
   `((k + 1/k)/2, (k − 1/k)/2)`, and every normalized pair is the one of its own `k`.
   So the normalized rational boosts **are** the nonzero rationals under multiplication.
4. Positive `k` gives positive `a` (the time direction is kept), and positive factors are
   closed under composition.
5. The 3/5 boost of DER-9708 has `k = 2`; twice it is `(17/8, 15/8)`, speed 15/17
   (`k = 4`, speed `(k² − 1)/(k² + 1)`).

Velocity addition `v₁₂ = (v₁ + v₂)/(1 + v₁v₂)` is not a separate input: it is the
composition law (1) read through `v = b/a`, and it is checked exactly in Rust.

## Terms

The result holds on these terms (OWE-10600, `lorentzian_interval_terms`): one spatial
dimension, the interval `t² − x²` with `c = 1`, maps of the boost form over the rationals,
and `a² − b² = 1`. Host: Lean 4.33 core (`S0_lean_core_host`). Nothing here derives the
interval, the clock law, the value of `c`, or why the maps are linear. That is owed to
sub-derivations 6.2 and 6.4 (a declared step relation or walk), or to a decisive negative.

## Maps test

Presentations: boost coefficient pairs `(a, b)` and Doppler factors `k`. Maps: `k = a + b`
and `k ↦ ((k + 1/k)/2, (k − 1/k)/2)`. Readout: the composite boost. The two presentations
are inverse to each other on normalized pairs (Lean, `eq_fromDoppler`,
`fromDoppler_doppler`), and composition descends to multiplication (`doppler_compose`).
Scoped pass on the declared domain; it says nothing about walks.

## Checks

- Lean: [RationalBoostGroup.lean](../../../../fm/lean/Math/WitnessedDifference/RationalBoostGroup.lean),
  receipt [lean.json](evidence/lean.json): 28 theorems, axioms `propext` and `Quot.sound` only.
- Rust: [rational_boost_group.rs](../../../../code/rust/checks/checks_g02/rational_boost_group.rs)
  and [test_rational_boost_group.rs](../../../../code/rust/checks/checks_g02/tests/test_rational_boost_group.rs)
  (7 tests). The census of normalized pairs in lowest terms (denominator ≤ 24, numerators
  ≤ 80) is found by integer search, independently of the `k` formula, then compared with it.
  On the census: faithful `k` label, group laws, composite map equal to applying both maps
  on a rational grid with the interval kept, exact velocity addition, and the converse of
  (4) (positive `a` iff positive `k`) for `k = m/n`, `|m|, n ≤ 9`. Negative controls: an
  unnormalized pair scales the interval; `a² + b² = 1` is not a boost; `k = 0` labels
  nothing; `41/40` lies outside the census window.
- Mutations: [test_rational_boost_group_mutations.rs](../../../../code/rust/checks/checks_g09/tests/test_rational_boost_group_mutations.rs),
  eight statement mutations that must fail to compile.

```text
lake build WitnessedDifference.RationalBoostGroup
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --test test_rational_boost_group
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_rational_boost_group_mutations
```

## Not claimed

The converse of (4) in Lean; boosts in more than one spatial dimension (where boosts do not
commute); any link between the cone kept here and a propagation bound of a walk (6.4).
