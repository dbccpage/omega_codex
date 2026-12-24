# DER-12302 · Finite bookkeeping does not force weight keeping under mixing

Milestone 3 (L1 to L2). Answers the question of OWE-10300 in the negative and opens OWE-10302.
Source: an external model run (GPT-6.2 Astra, run from Jeremy's laptop, 2026-11-18). The run
reported a Lean core file on the laptop; that file is not in the repository, so the proofs were
written again here.

- Lean: [`fm/lean/Math/WitnessedDifference/WeightKeepingNotForced.lean`](../../../fm/lean/Math/WitnessedDifference/WeightKeepingNotForced.lean), 18 theorems, core only, no imports, axioms within `propext` and `Quot.sound`.
- Receipt: [`lean_receipts/wdp_weight_keeping_not_forced_verification.json`](evidence/lean_receipts/wdp_weight_keeping_not_forced_verification.json).
- Rust: [`mixing_classification.rs`](../../../code/rust/math/information_theory/information/mixing_classification.rs); checks [`test_mixing_classification.rs`](../../../code/rust/checks/checks_g07/tests/test_mixing_classification.rs) and 6 statement mutations in [`test_weight_keeping_not_forced_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_weight_keeping_not_forced_mutations.rs).

## In plain words

OWE-10300 asks why a readout should keep weight under mixing. Four bookkeeping terms were
proposed as a source: finite carriers, additivity over disjoint pieces, reversible recoding, and
a common unit. They do not force it. The readout that counts marks, `R1(a, b) = |a| + |b|`, meets
all four, and mixing sends `(1, 0)` to `(1, 1)` (scale 2) but `(1, 1)` to `(2, 0)` (scale 1).

Why: reversible recoding keeps the *number of records*, not the *weight of each record*. The two
singletons `(1, 0)` and `(0, 1)` are disjoint pieces, but their images `(1, 1)` and `(1, −1)`
cancel in the second column. Mixing does not take disjoint partitions to disjoint partitions.

## What is checked in Lean

| Claim | Theorems |
|---|---|
| `M : C n → D n` and `I : D n → C n` are inverse (exact integer decoder by parity) | `encode_mem`, `decode_encode`, `decode_mem`, `encode_decode`, `bijection` |
| `M` is not onto the integers; `M M = 2`; no finite closed set holds a nonzero pair | `mix_not_onto`, `mix_twice`, `iterate_first`, `no_finite_closed_set` |
| `|a| + |b|` adds over sign-compatible pieces and is normalised | `natAbs_add_compatible`, `r1_additive`, `r1_zero`, `r1_unit_left`, `r1_unit_right` |
| No rational scale on `C 1` | `r1_table_10`, `r1_table_11`, `no_common_scale` |
| The four terms hold and weight keeping fails | `bookkeeping_does_not_force_keeping` |

## Status of OWE-10300

Weight keeping under mixing is an independent term. It stays owed as a term, not as a result
waiting for a proof from these four. OWE-10300 now says so. What could still supply it is a term
beyond the four; OWE-10302 names two candidates.

## What is not claimed

- The uniqueness of `R1` inside the power-sum class and the sector-only weakening of additivity
  (both in the source) are not checked here.
- Nothing about finite rings `Z/N` with 2 invertible.
- No claim that a pair-carrier refinement for the square fails (open, OWE-10302).

## Why it matters

**Physics.** Counting marks is the L1 reading; it is reversible and additive and still does not
keep weight under mixing. The step to L2 is a choice of what to keep, not bookkeeping.

**Reasoning engine.** "Lossless re-encoding" and "conserved total" are different requirements. An
engine that infers the second from the first is wrong on a three-line example.

## Open

- **OWE-10302**: which integer-linear recodings preserve disjoint partitions; a pair-carrier
  refinement `P(Ms) ≅ P(s) ⊔ P(s)` for the square.
