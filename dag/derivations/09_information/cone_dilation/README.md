# DER-12601 · Scale is not kept: dilation keeps the cone and scales the interval

Milestone 6 (special relativity: maps that keep the cone), sub-derivation 6. Discharges
OWE-6393 in one spatial dimension. Plan:
[top_ten_milestones.md](../../08_spine/milestones/top_ten_milestones.md#milestone-6-special-relativity-maps-that-keep-the-cone).

## Statement

On the terms of DER-12600 (interval `t² − x²`, `c = 1`, rationals; OWE-10600), with the
dilation `(t, x) ↦ (Lt, Lx)` and the future cone `0 ≤ t ∧ x² ≤ t²`:

1. Dilation multiplies the interval by `L²`.
2. For `L > 0` it keeps the future cone exactly: an event is in the cone iff its image is.
3. It keeps the interval of every displacement exactly when `L² = 1`.
4. For `L² ≠ 1` it is no normalized boost (they differ at `(1, 0)`); it commutes with every
   boost.
5. The cone readout does not determine the interval: `(1, 0)` and `(2, 0)` are both in the
   future cone, with intervals 1 and 4. So the interval is not a function of cone membership.
6. Fixture (one spatial dimension): `L = 2` takes the interval of `(1, 0)` from 1 to 4, of
   the spacelike `(1, 2)` from −3 to −12, and keeps `(1, 1)` on the cone.

## Maps test

Presentations: events; maps: positive dilations and normalized boosts; readouts: cone
membership and the interval. Cone membership descends along both families of maps. The
interval descends along boosts and fails along dilations with `L² ≠ 1`; (5) is the explicit
pair with equal cone readout and different interval. So the scale is a separate readout:
nothing in the cone order fixes it. Scoped result on the declared domain.

## Terms

`S0_lean_core_host` and `lorentzian_interval_terms` (OWE-10600). The cone is the cone of the
supplied interval; no walk or step relation produces it here.

## Checks

- Lean: [ConeDilation.lean](../../../../fm/lean/Math/WitnessedDifference/ConeDilation.lean), receipt
  [lean.json](evidence/lean.json): 12 theorems, axioms `propext` and `Quot.sound` only.
- Rust: [cone_dilation.rs](../../../../code/rust/checks/checks_g02/cone_dilation.rs) and
  [test_cone_dilation.rs](../../../../code/rust/checks/checks_g02/tests/test_cone_dilation.rs)
  (5 tests), exact rationals in one and two spatial dimensions: the OWE-6393 fixture
  `t = 1, x = (1, 1), L = 2` (ℓ₁ radius 2, Euclidean radius² 2, interval −1 → −4); positive
  dilations keep the Euclidean and the Manhattan cone exactly and scale the interval by `L²`
  on grids of 49 and 343 events and six scales; only `L = 1` among them keeps the interval,
  and `L = −1` keeps it but swaps future and past; the descent counterexample; and in two
  spatial dimensions the two dilation-invariant cones differ at `(1, (3/5, 3/5))`, so
  dilation invariance does not fix isotropy either.
- Mutations: [test_cone_dilation_mutations.rs](../../../../code/rust/checks/checks_g09/tests/test_cone_dilation_mutations.rs),
  seven statement mutations that must fail to compile.

## Not claimed

The two-dimensional statements are Rust checks on grids, not Lean theorems. Nothing here
says which scale a walk would pick (6.4) or how a scale could be read from counting (6.5).
