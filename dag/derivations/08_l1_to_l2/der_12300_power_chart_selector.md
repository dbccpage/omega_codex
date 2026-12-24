# DER-12300 · Which power chart keeps weight under two-sector mixing

Milestone 3 (L1 to L2), sub-derivation 3.6 of
[`top_ten_milestones.md`](../08_spine/milestones/top_ten_milestones.md), together with the first
piece of the IMG-03 slice Jeremy approved on 2026-11-17. Opens OWE-10300.

- Lean: [`fm/lean/Math/WitnessedDifference/PowerChartSelector.lean`](../../../fm/lean/Math/WitnessedDifference/PowerChartSelector.lean), 27 theorems, core only, axioms within `propext` and `Quot.sound`, imports `WitnessedDifference.TwoMoves`.
- Receipt: [`lean_receipts/wdp_power_chart_selector_verification.json`](evidence/lean_receipts/wdp_power_chart_selector_verification.json).
- Rust: [`power_chart_selector.rs`](../../../code/rust/math/information_theory/information/power_chart_selector.rs); checks [`test_power_chart_selector.rs`](../../../code/rust/checks/checks_g07/tests/test_power_chart_selector.rs) and 8 statement mutations in [`test_power_chart_selector_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_power_chart_selector_mutations.rs).

## In plain words

DER-11040 showed that "adds up over disjoint pieces" gives the weighted L1 gauges. This node
asks a different question of the same gauges: what survives when two sectors are mixed, the
pair (a, b) re-presented as (a + b, a - b)? Among the gauges w₀|a|^p + w₁|b|^p, the ones that
come out as a fixed multiple of themselves for every state are exactly the equal-weight
squares, and the multiple is 2. L1 fails. So the two requirements pick different charts:
disjoint additivity picks weighted L1, mixing picks the equal-weight square, and neither
follows from the other.

This is the L1-to-L2 step stated as a conditional with its terms on the table. It is not a
derivation that the world uses squares. It says: *if* a readout must keep weight under mixing,
*then* the readout is the square. Why a readout should keep weight under mixing is the open
term OWE-10300.

## The comparison class, pinned (as the plan asks)

| Item | Choice in this node |
|---|---|
| Carrier | two sectors, each an integer: states `(a, b) : Int × Int` |
| Chart | `G(a, b) = w₀ \|a\|^p + w₁ \|b\|^p` |
| Exponent range | natural `p ≥ 1` (`p = 0` is a countermodel, below) |
| Coefficient carrier | integers; weights `w₀, w₁ > 0` |
| Allowed mixing map | the exchange `H(a, b) = (a + b, a − b)`; reversible over the rationals (`H H = 2`), not onto the integers |
| Weight keeping | `G(H x) = c · G(x)` for **every** integer state `x`, one integer scale `c` |

## What is checked in Lean

1. **Selector** (`selector`): for `p ≥ 1` and positive weights, `KeepsWeight w₀ w₁ p ↔ w₀ = w₁ ∧ p = 2`.
   The proof reads three states: `(1, 0)` and `(0, 1)` force equal weights and scale 2
   (`keeping_forces_scale_two`); `(1, 1)` then forces `2^p = 4` (`keeping_forces_exponent_two`).
   The converse is the identity `(a + b)² + (a − b)² = 2(a² + b²)` (`square_identity`).
2. **Countermodels at each edge of the class.**
   - L1 does not keep weight (`l1_does_not_keep`).
   - Unequal weights on squares do not (`unequal_squares_do_not_keep`).
   - Exponent 0: the constant gauge keeps weight with scale 1 (`zero_exponent_keeps`). The
     exponent range must exclude it.
   - Zero weights keep weight trivially (`zero_weights_keep`).
   - The swap `(a, b) ↦ (b, a)` keeps every equal-weight chart at every exponent
     (`swap_keeps`, `swap_selects_no_exponent`). With only permutations as mixing maps nothing
     is selected: it is the mixing, not the symmetry, that picks the square.
3. **What follows for OWE-14, OWE-15, OWE-16 inside this class.**
   - With equal weights and scale 2, weight keeping under `H` *is* the parallelogram law of the
     one-sector gauge (`keeps_iff_parallelogram`).
   - The exponent-2 gauge on the integer line is a `TwoMoves.Comparison` (`squareComparison`)
     whose capacity conservation holds (`square_capacity_conservation`): the law OWE-15 names
     holds in this class.
   - Through DER-82's `law_implies_reciprocity`, its reciprocity holds (`square_reciprocity`):
     the law OWE-14 names holds in this class.
   - OWE-16 does **not** follow: `H` is not onto the integers (`mix_not_onto`) and the scale
     is forced to 2 (`no_unit_scale`), so a normalised exchange needs a scalar outside the
     integer carrier (compare DER-62 `int_two_mul_sq_ne_sq`).
4. **Four-point check on Gaussian integers** (IMG-03 names cyclic C4 phases). The transform
   `F_k = Σ_j i^(jk) x_j` multiplies the sum of squared moduli by 4 (`c4_parseval`), and the L1
   of the real parts has no common scale (`c4_l1_not_scaled`: the unit goes to four units,
   the constant vector to a single entry 4).

## What is not claimed

- OWE-14, OWE-15, OWE-16 and IMG-03 are not discharged. OWE-15 is about the counting cost,
  which violates the law (DER-85: `countCapacity_violates_law`); this node says only that the
  law holds for the chart the selector picks.
- The selector is one bundle of terms (one mixing map, weight keeping for all states, one
  scale). Calling the bundle one term does not discharge anything; the plan's warning holds.
- One mixing map is used. A larger class of reversible maps, other exponents (rational `p`),
  more than two sectors, and complex charts are not treated.
- No minimum is claimed. Nothing here reads a physical system.

## Why it matters

**Physics.** Jeremy's reading is that L1 weights are Born weights and L1 and L2 are two
presentations of one object, linked by squaring. This node makes one joint of that reading
exact: on integer sectors the square is not chosen for convenience, it is the only power chart
that survives the exchange. On Gaussian-integer sectors with arbitrary separable readouts it is
not: every PSD quadratic form survives, and the square of the modulus needs quarter-turn
invariance as a further term ([DER-12301](der_12301_mixing_classification.md), OWE-10301). The price is visible: the exchange doubles weight, so a weight-preserving version
needs √2, which the integers do not hold (OWE-16). That is where amplitudes leave the integer
carrier.

**Reasoning engine.** A summary that keeps per-sector magnitudes in L1 is not stable under
re-presentation by mixing; one that keeps squares is. An engine that compresses evidence by
L1 and then mixes it will change its own totals for no reason in the data. The Rust check is
a test an engine summary can be run against (Milestone 3.9 and Milestone 10).

## Open

- **OWE-10300**: why a readout should keep weight under the mixing map for every state. It does
  not follow from finite carriers, disjoint additivity, reversible recoding and normalisation
  ([DER-12302](der_12302_weight_keeping_not_forced.md)); it is an independent term. IMG-03
  waits on this term (`mixing_weight_keeping_terms`) besides OWE-14, OWE-15 and OWE-16.
- Next slices of Milestone 3: more sectors and the full group of signed permutations with the
  exchange; rational exponents; the readout section and lost fibres (3.8).
