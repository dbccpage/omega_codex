import WitnessedDifference.LggrIFiveTraceSource
import WitnessedDifference.EvaluatorGluingDefect

/- Recovery, not a new derivation: source Bool multiplication is transported
to DER-162's conjunction. The existing source proofs are deliberately not used
to prove B1 or D1 below. Their original file remains unchanged. -/
namespace LggrSemanticRecovery
open WitnessedDifference.EvaluatorGluingDefect

theorem source_delta_eq_omega (a b g : Bool) :
    PaperAE004.deltaEval a b g = delta ⟨a, b, g⟩ := by
  cases a <;> cases b <;> cases g <;> rfl

theorem recover_B1 : PaperAE004.deltaEval true true false = -1 := by
  rw [source_delta_eq_omega]
  exact lggr_triple_delta

theorem recover_D1 (a b g : Bool) :
    PaperAE004.deltaEval a b g = -1 ∨
    PaperAE004.deltaEval a b g = 0 ∨
    PaperAE004.deltaEval a b g = 1 := by
  simp only [source_delta_eq_omega]
  exact delta_trichotomy ⟨a, b, g⟩

-- B1 is a realizable counterexample, not an implication from false premises.
theorem local_passes_do_not_force_global :
    ¬ (∀ a b g : Bool, a = true → b = true → g = true) := by
  intro claim
  have bad := claim true true false rfl rfl
  exact Bool.noConfusion bad

def comparisonRows : List String :=
  [false, true].flatMap fun a =>
    [false, true].flatMap fun b =>
      [false, true].map fun g =>
        s!"ROW {a} {b} {g} {PaperAE004.deltaEval a b g} {delta ⟨a,b,g⟩}"

#eval comparisonRows.forM IO.println
#print recover_B1
#print recover_D1
#print axioms source_delta_eq_omega
#print axioms recover_B1
#print axioms recover_D1
#print axioms local_passes_do_not_force_global
end LggrSemanticRecovery
