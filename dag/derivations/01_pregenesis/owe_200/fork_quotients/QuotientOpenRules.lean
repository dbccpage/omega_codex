import QuotientRules

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Primitives
universe u v
set_option maxRecDepth 32768
set_option maxHeartbeats 900000


theorem lift_iota : OpenJudgment computationEnv 6 liftRule := by
  have mem : computationEnv.defeqs liftRule := Or.inl rfl
  have wf := (telescope_formed computation_ordered (Γ := []) trivial
    ((computation_ordered.defEqWF mem).1.isType computation_ordered (Γ := []) trivial) 6).1
  apply under_lambdas computation_ordered _ wf (inferred_hasType rfl) (inferred_hasType rfl)
  exact .extra (df := liftRule) (ls := [.param 0,.param 1]) mem (by decide) rfl

theorem ind_iota : OpenJudgment computationEnv 5 indRule :=
  .proofIrrel (inferred_hasType rfl) (inferred_hasType rfl) (inferred_hasType rfl)

#print axioms lift_iota
#print axioms ind_iota

end Owe200.ForkSets.Quotients
