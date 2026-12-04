---
id: "DER-348"
code: "ACT-RELABEL-NOETHER"
title: "A Finite Noether Statement for One Relabelling: When a Relabelling with an Inverse Keeps Every Step Cost, a Middle Configuration Is Stationary for It Exactly When the Charge of the Step In Equals the Charge of the Step Out, so the Charge Is the Same on Every Step of a Path with Stationary Interior; for the Quadratic Cost and the Shift the Charge Is 4a Times the Step"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.RelabelNoether"
lean_file: "fm/lean/Math/WitnessedDifference/RelabelNoether.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_relabel_noether_verification.json"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-343"
  - "DER-344"
children:
  - "OWE-46"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_relabel_noether_mutations.rs"
  - "code/rust/tests/spine/succession.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-348: A Finite Noether Statement for One Relabelling: When a Relabelling with an Inverse Keeps Every Step Cost, a Middle Configuration Is Stationary for It Exactly When the Charge of the Step In Equals the Charge of the Step Out, so the Charge Is the Same on Every Step of a Path with Stationary Interior; for the Quadratic Cost and the Shift the Charge Is 4a Times the Step

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), SUPPLIED (an input of the statement), READING (an interpretation that no theorem states), OPEN (no answer is claimed).

SUPPLIED: a type `V` of configurations; a cost `L : V → V → Int` on steps (admission `S5_additive_cost_target`); maps `s, t : V → V` with `Symmetry L s t`, that is `t (s x) = x`, `s (t x) = x` and `L (s x) (s y) = L x y` for all `x`, `y`. No phase and no amplitude carrier is used.

Definitions.

- `twoStepCost L x0 x x2 = L x0 x + L x x2`.
- `charge L s t u v = L u (s v) − L u (t v)`.
- `StationaryAt L s t x0 x x2`: `twoStepCost L x0 (s x) x2 = twoStepCost L x0 (t x) x2`.

DERIVED, each under `Symmetry L s t` unless stated:

1. `action_kept`: for every `FinitePath` `p` over the full step relation, the `duration` of the image of `p` under `s` equals the `duration` of `p`, with step cost `L`. `keep_inverse`: `L (t x) (t y) = L x y`.
2. `odd_variation`: `twoStepCost L x0 (s x) x2 − twoStepCost L x0 (t x) x2 = charge L s t x0 x − charge L s t x x2`.
3. `stationary_iff_charge_kept`: `StationaryAt L s t x0 x x2 ↔ charge L s t x0 x = charge L s t x x2`.
4. `charge_conserved`: for `p : Nat → V` and `n`, if `StationaryAt L s t (p i) (p (i + 1)) (p (i + 2))` for every `i < n`, then `charge L s t (p i) (p (i + 1)) = charge L s t (p 0) (p 1)` for every `i ≤ n`.
5. `involution_charge_zero` (no hypothesis on `L`): `charge L s s u v = 0`.
6. `shift_symmetry`: on the integers, `quad a x y = a (y − x)²` satisfies `Symmetry (quad a) (x + 1) (x − 1)`. `quad_charge`: its charge on the step `u → v` is `(a (v − u) + a (v − u)) + (a (v − u) + a (v − u))`. `quad_stationary_has_equal_steps`: for `a ≠ 0`, under the hypothesis of item 4, `p (i + 1) − p i = p 1 − p 0` for every `i ≤ n`.
7. `needs_symmetry`: for the cost `x y` on the integers and the shift, `StationaryAt` holds at `(1, 5, −1)` and the charges of the steps `1 → 5` and `5 → −1` differ.

## §2. Derivation

Step 1 (action). The relabelling is a `Relabel` of the full step relation to itself. `total_kept` of DER-343 says a relabelling that keeps every step cost keeps the total of every path; the hypothesis is the field `keep`. `keep_inverse` applies `keep` at `t x`, `t y` and rewrites with `s (t x) = x`.

Step 2 (one configuration). By `keep` at `x`, `t x2`: `L (s x) x2 = L x (t x2)`. By `keep_inverse` at `x`, `s x2`: `L (t x) x2 = L x (s x2)`. So

`twoStepCost L x0 (s x) x2 − twoStepCost L x0 (t x) x2 = (L x0 (s x) − L x0 (t x)) − (L x (s x2) − L x (t x2))`,

which is `odd_variation`. The left side is zero exactly when `StationaryAt` holds, which gives `stationary_iff_charge_kept`.

Step 3 (a path). Induction on `i`: the charge of step `i + 1` equals the charge of step `i` by item 3 at the stationary configuration `p (i + 1)`.

Step 4 (fixture). `shift_symmetry` is `(y + 1) − (x + 1) = y − x`. `quad_charge` is the identity `a (d + 1)² − a (d − 1)² = 4 a d` with `d = v − u`, by normalising products and linear arithmetic. `quad_stationary_has_equal_steps` cancels `a` from the equality of charges of item 4. `needs_symmetry` is decided by evaluation: both two-step costs are 0, and the charges are 2 and 10.

**Rust verification.** `cargo test --offline --locked --manifest-path code/rust/Cargo.toml --test spine_succession relabel_noether` runs eight tests in checked `i128` arithmetic. On every cost table on three residues with entries in `{−1, 0, 2}` and on four residues with entries in `{0, 1}` that a rotation keeps (342 pairs of table and rotation over five rotations; a table kept by more than one rotation is counted once for each): items 2 and 3 for all `x0, x, x2`; a stationary interior exactly when the charge is the same on every step, for all paths of five configurations; item 1 for all paths of four configurations. Zero charge for the rotation of four residues by two on a sample of all tables. Tables the rotation does not keep with a stationary configuration across which the charge changes, and the Lean countermodel. Item 6 on the integers `−3..=3` with `a` in `−3..=3`. Refusal of invalid inputs, including paths of one and two configurations with a configuration outside the carrier. A mirror on finite instances, not a proof.

## §3. Lean Correspondence

| Statement | Lean declaration |
|---|---|
| Symmetry, two-step cost, charge, stationarity | `Symmetry`, `twoStepCost`, `charge`, `StationaryAt` |
| The action of every path is kept | `relabel`, `action_kept`, `keep_inverse` |
| Noether at one configuration | `odd_variation`, `stationary_iff_charge_kept` |
| Noether along a path | `charge_conserved` |
| A relabelling that is its own inverse | `involution_charge_zero` |
| Quadratic cost and the shift | `quad`, `shift_symmetry`, `quad_charge`, `quad_stationary_has_equal_steps` |
| The symmetry is needed | `needs_symmetry` |

All 10 theorems are in namespace `WitnessedDifference.RelabelNoether`; their axioms are within `propext` and `Quot.sound` (receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_relabel_noether_verification.json`).

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03). The relabelling and its inverse are hypotheses of each statement.

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-03` (requires_admission): the per-step integer cost is an input.
- from `DER-343` (derives): `Relabel`, `push` and `total_kept` give `action_kept`.
- from `DER-344` (derives): the full step relation `Full` is imported.
- to `OWE-46` (motivates_bridge; OWED): the statement over real configurations with a one-parameter group and a derivative stays owed.

Compared and not imported: DER-107 (`charge_const`), DER-345 (`amp_relabel`).

## §5. Source Provenance and Differences from the Source

New statements for the sixth slice of the study "where action first appears" of 2026-11-13. Nothing is copied from a legacy repository. DER-107 already carries a first-order statement of the same shape for integer polynomial weights on pairs of integers, with a supplied generator and dual numbers. The statement here differs: any type of configurations, any integer cost, a relabelling with an inverse in place of a generator, a finite difference in place of a derivative.

Named modelling inputs (not Lean axioms): the cost, the relabelling with its inverse, and the fixtures `quad` and the cost `x y`.

## §6. Limits and What Is Not Claimed

- Stationarity is tested against one variation only: the middle configuration moved one place forward and one place back along the relabelling.
- For a relabelling that is its own inverse the charge is zero and stationarity always holds, so the statement has content only when `s` and `t` differ.
- The converse of item 4 is not a Lean statement; it is checked on the finite instances of the Rust mirror.
- READING: `4 a (v − u)` as a discrete momentum. No theorem states it.
- Not claimed: a relabelling without an inverse, a cost kept only up to a function of the ends, any link to a phase or to the path sum, real configurations, a derivative, any limit, or that the cost is a physical action.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
