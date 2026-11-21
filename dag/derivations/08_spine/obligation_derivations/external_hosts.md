# External Lean hosts

The interpreter and real-analysis comparisons use Lean 4.33.0 and Mathlib commit `db584cd6d46c92f209a44c0f1c829460d327499d`. The repository's default core build has a separate theorem inventory. The external census records source SHA-256 values and the dependencies reported by Lean for each declaration. The principal external results use `propext`, `Quot.sound` and `Classical.choice`. [External census](evidence/external_host_verification.json)

**OWE-55 and OWE-63.** The three TFQM source files were compiled unchanged at revision `fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d` against this Mathlib version. Their original manifest pins another Mathlib revision. In the comparison, `eval_agrees` identifies the two evaluation graphs and `translate_onto` covers all Mathlib programs. The finite subtype of supported states is closed under the transition table. Mapping the repository tape lists to their blank quotients commutes with each transition, and induction lifts every finite run. The canonical start word represents the exact initial tape on every input. The positional digit map is injective on the full finite alphabet. The resulting `no_mathlib_decider` quantifies over every finite word and every Mathlib program. [Evaluation](../../../../lean4/ExternalHosts/KleeneEvaluation.lean) · [Machine and diagonal theorem](../../../../lean4/ExternalHosts/FixedInterpreter.lean) · [Pinned TFQM source](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d/lean4)

**OWE-204.** `derivative_bridge` relates the classical real derivative to the exact core increment predicate. `real_mean_value` constructs a witness on each subinterval from continuity and interior differentiability. `default_unclipped`, `component_derivatives` and `default_mean_value` verify these hypotheses and their consequence for the default score on the paper interval. [Real curve](../../../../lean4/ExternalHosts/ActivationReal.lean)

## Replay

Run from the Omega Codex root with its pinned Lean and Lake on PATH. The scratch directory holds the external sources and compiled objects.

```bash
set -eu
repo=$(pwd)
scratch=$(mktemp -d)
math="$scratch/mathlib"
host="$scratch/host"
mkdir -p "$host/ExternalHosts"
lake build +Computation.CanonicalStartWord +WitnessedDifference.SingleCrossing
git clone --depth 1 --branch v4.33.0 https://github.com/leanprover-community/mathlib4.git "$math"
test "$(git -C "$math" rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
(
  cd "$math"
  lake build Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.SpecialFunctions.Sqrt \
    Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring \
    Mathlib.Computability.PartrecCode Mathlib.Computability.TuringMachine.ToPartrec \
    Mathlib.Computability.Halting Mathlib.Data.Nat.Log Mathlib.Data.List.Infix \
    Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Sum \
    Mathlib.Data.Finset.Card Mathlib.Logic.Relation Mathlib.Algebra.BigOperators.Fin
)
export LEAN_PATH="$host:$repo/.lake/build/lib/lean:$math/.lake/build/lib/lean"
for dep in "$math"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dep"; done
ref=fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d
(
  cd "$host"
  for m in GenesisComputation GenesisCompTM GenesisCompUniv; do
    curl -fsSLo "$m.lean" "https://raw.githubusercontent.com/dbccpage/theory_of_finite_quantum_mechanics/$ref/lean4/$m.lean"
    lean -o "$m.olean" "$m.lean"
  done
)
for m in ActivationReal KleeneEvaluation FixedInterpreter; do
  lean -o "$host/ExternalHosts/$m.olean" "lean4/ExternalHosts/$m.lean"
done
lean --stdin <<'LEAN'
import ExternalHosts.ActivationReal
import ExternalHosts.FixedInterpreter
#print axioms ExternalHosts.ActivationReal.default_mean_value
#print axioms ExternalHosts.FixedInterpreter.no_mathlib_decider
LEAN
```
