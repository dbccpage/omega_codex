# DER-12304 · Inner separability and mixing force the square of the modulus

Milestone 3 (L1 to L2), after [DER-12301](der_12301_mixing_classification.md). Opens OWE-10304
and OWE-10305. Source: an external model run (ChatGPT GPT-6 Astra Pro, 2026-11-18) whose Lean was
axioms only; the proofs here are new.

- Lean: [`lean4/WitnessedDifference/InnerSeparability.lean`](../../../lean4/WitnessedDifference/InnerSeparability.lean), 9 theorems, core only, imports `WitnessedDifference.MixingClassification`, axioms within `propext` and `Quot.sound`.
- Receipt: [`lean_receipts/wdp_inner_separability_verification.json`](lean_receipts/wdp_inner_separability_verification.json).
- Rust: [`mixing_classification.rs`](../../../code/rust/src/spine/information/mixing_classification.rs); checks in [`test_mixing_classification.rs`](../../../code/rust/checks/checks_g07/tests/test_mixing_classification.rs) (module `inner_separability`) and 6 statement mutations in [`test_inner_separability_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_inner_separability_mutations.rs).

## In plain words

DER-12301 left a gap: mixing keeps every PSD form, and the square of the modulus needed the
quarter turn. Here is a bookkeeping term that closes the gap instead: read the inner pair by the
same additive rule as the outer pair, `q(m, n) = q(m, 0) + q(0, n)` (inner separability). With
it, *any* nonnegative readout kept by `M(m, n) = (m + n, m − n)` is zero or `w(m² + n²)` at
scale 2. No quadratic shape is assumed; the proof uses the four axial states and the
second-difference recurrence of DER-12301 on one coordinate.

The term is recorded as `inner_separability_terms` (OWE-10304). Reading `w` as a probability is
a separate, interpretive term (`weight_as_probability_terms`, OWE-10305), not checked here.

## Inside the quadratic family

| Law | Exact condition | Lean |
|---|---|---|
| `M` alone | `C = A − D` (the source's `C = A − 2B`); `3m² + 2mn + n²` passes and is not the square | `m_law_iff`, `m_law_counterexample` |
| `M'(m, n) = (m − n, m + n)` alone | `A = C`, `D = 0` | `mprime_law_iff` |
| quarter turn | the same as `M'` | `mprime_law_iff_quarter_turn` |
| two equalities `q(1,1) = 2q(1,0)`, `q(1,1) = q(1,0) + q(0,1)` | `A = C`, `D = 0` | `certificate` |

So `M'` is not a cheaper term than the quarter turn; it is the same term. The finite certificate
works only inside the quadratic family: a split function by residues mod 3 passes both equalities
and is not `w(m² + n²)` (`mod3_certificate_without_background`; this example is built here and
may differ from the source's mod-3 example). Typed depth does not force the square either: the
block form `I ⊗ Q*` with `Q* = 3m² + 2mn + n²` keeps the `M` law at every depth (Rust, depths 1
to 3; not in Lean).

## What is not claimed

- Integer values; the rational statement and the group `⟨M, M'⟩` with its orbits are not checked.
- Nothing about where inner separability comes from (OWE-10304) or about probabilities (OWE-10305).

## Why it matters

**Physics.** There are now two exact routes to `|z|²` from mixing: a symmetry term (quarter turn,
OWE-10301) or a bookkeeping term (inner separability, OWE-10304). The second reads the phase pair
the same way as the sector pair, which is closer to "presentations all the way down".

**Reasoning engine.** A two-number certificate is enough to tell the square from the rest, but
only once the readout is known to be quadratic. An engine that checks the certificate without the
background accepts the mod-3 function.
