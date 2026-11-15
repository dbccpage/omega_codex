# F2 Real-Host Omniscience Reductions and Constructive Bridge (Checkpoint)

Scoped Lean 4.33.0 development for **Milestone C** (and partial **Milestone D** prep) of the F2 reconstruction campaign, using the score-bounds proofs from PR #212.

## Status (Paused Checkpoint)

- `RealHostReductions.lean` compiles cleanly (`0` errors, `0` warnings) under `lake env lean` with axioms strictly in `{propext, Quot.sound}` (`0 Classical.choice`, `0 sorryAx`, no Mathlib).
- **Verified in `RealHostReductions.lean`:**
  1. **Omniscience Reduction 1 (`decidableLE_complete_archimedean_decides_halting`, `decidableLE_complete_archimedean_implies_lpo`):** Any carrier satisfying the literal F2 ordered-field binder (`[Field R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]`) together with `Archimedean R` and Cauchy `Completion R` constructively decides unbounded boolean search in `Type` (`HaltingDecider`) and entails `LPO` in `Prop`.
  2. **Omniscience Reduction 2 (`total_inv_complete_archimedean_implies_lpo`, `total_inv_selector_decides_halting`):** Even after dropping `DecidableLE` and `IsLinearOrder`, Lean core's total `Field.inv` (`0⁻¹ = 0`) combined with cotransitive/tight order, `Archimedean`, and Cauchy completion constructively entails `LPO` (and `HaltingDecider` when paired with a limit selector).
  3. **Omniscience Reduction 3 (`linear_order_complete_archimedean_implies_llpo`):** Even after dropping both `DecidableLE` and `Field`/`Inv`, `IsLinearOrder` (`a ≤ b ∨ b ≤ a`) combined with dyadic halving, `EudoxusArchimedean`, and Cauchy completion constructively entails `LLPO`.
  4. **Option (i) Constructive Real-Calculus Bridge Prototype (`ConstructiveRealHost`):** Over `[CommRing S] [LE S] [LT S] [LawfulOrderLT S] [IsPartialOrder S] [OrderedRing S]` with **no `DecidableLE`**, **no `IsLinearOrder`**, **no total `Inv`/`Field`**, **no `Archimedean`**, and **no `Completion`**, defines apartness-guarded division `pdiv` (`Apart h 0`), `HasConstructiveDerivAt`, and `ConstructiveUnitLocalMax`, proves the product rule (`cDeriv_mul`), activation-score derivative (`cActivation_derivative`), Fermat interior stationarity (`cLocal_max_deriv_zero`), and F2 interior local-maximum balance (`cActivation_interior_condition`), and constructs a two-way `F2RealHostAudit.Adapter` (`constructiveHostAdapter`) over every F2 ordered field `R` (inhabited on `Q`).

## Remaining Work on Resume

- Append Part 3b of `RealHostReductions.lean` (`RealHostPackage` conditional specialization, `rat_f2_end_to_end`, retained boundary/bowl/cusp/jump counterexamples).
- Add `OracleSuffix.lean`, `sources.json`, `axioms.txt`, `theorem_types.txt`, `comparison.tsv`, and the independent Rust checker `code/rust/checks/checks_g09/tests/test_f2_real_host_decision.rs`.
- Complete **Milestone E** (`gemini/f2-dag-registration` — DAG/spine/atlas registration, `lean.json` receipts, census updates, full workspace check, and final 8-part decision packet).
- Partial-closure status preserved: no Cauchy-complete real host is constructed; `OWE-46` and `OWE-204` remain `OWED`.

## Verification

Run from the repository root in Bash.

```bash
set -e
lake build WitnessedDifference.ActivationScore WitnessedDifference.DyadicPresentation
for module in \
  f2_interval_domain/IntervalDomain \
  f2_fundamental_calculus/FundamentalCalculus \
  f2_dyadic_schedules/DyadicSchedules \
  f2_minimum_polynomial/MinimumPolynomial \
  f2_score_bounds/ScoreBounds \
  f2_real_host_audit/CompatibilityProbe
do
  source="dag/derivations/09_information/$module"
  output=".lake/build/lib/lean/$source.olean"
  mkdir -p "$(dirname "$output")"
  lake env lean -o "$output" "$source.lean"
done
lake env lean dag/derivations/09_information/f2_real_host_decision/RealHostReductions.lean
```
