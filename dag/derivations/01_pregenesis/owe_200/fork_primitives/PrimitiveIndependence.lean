import ForkComputations

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Owe200.ForkSets.Logic (name equation instanceBody)
universe u

def logicalEnv := (build rulesEnv Logic.definitions).getD .empty

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem source_built : build rulesEnv Logic.definitions = some logicalEnv := rfl
theorem logical_ordered : logicalEnv.Ordered := (certified_stream source_built).ordered rules_ordered

theorem object_propext : logicalEnv.HasType 0 [] (.const ``propext []) extH.type := inferred_hasType rfl
theorem choice_absent : logicalEnv.constants ``Classical.choice = none := rfl

/-- The full native policy permits quotient initialization. This particular
    reference environment cannot type its eliminator under the native name. -/
theorem missing_quotient_lift {U Γ ls T} (wf : OnCtx Γ (logicalEnv.IsType U)) :
    ¬ logicalEnv.HasType U Γ (.const ``Quot.lift ls) T := by
  intro typed
  obtain ⟨ci, present⟩ := supported_typed logical_ordered wf typed
  have missing : logicalEnv.constants ``Quot.lift = none := rfl
  rw [missing] at present
  cases present

private theorem not_equation : logicalEnv.defeqs (equation ``Not vexpr(fun p : Prop => p → False) vexpr(Prop → Prop)) :=
  Or.inr (Or.inr (Or.inl rfl))

private theorem formula_equation (weak : Bool) :
    logicalEnv.defeqs (equation (name weak) (.forallE (.sort .zero) (instanceBody weak)) (.sort .zero)) := by
  cases weak
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

theorem extended_model (V : Type u) [SetTheory V] {F ds} (s : Stream logicalEnv ds F) :
    ∃ C : Symbols (Value V), Satisfies operations C F ∧ C ``False [] = bottom ∧ C ``Or [] = disjunction := by
  have built := certified_stream source_built
  obtain ⟨base, baseOk, fromRules⟩ := ForkSets.stream_meaning rules_ordered (rules_model V) built
  obtain ⟨C, model, fromBase⟩ := ForkSets.stream_meaning logical_ordered baseOk s
  have keep (n : Name) (inRules : rulesEnv.contains n) : C n [] = withRecs V n [] := by
    obtain ⟨val, found⟩ := inRules
    exact (fromBase n ⟨val, built.extends.constants found⟩ []).trans (fromRules n ⟨val,found⟩ [])
  exact ⟨C, model, keep ``False ⟨_,rfl⟩, keep ``Or ⟨_,rfl⟩⟩

/-- Both published formulas remain independent with object-level propext,
    the two dependent recursors and their constructor equations installed. -/
theorem independence (V : Type u) [SetTheory V] {F ds} (s : Stream logicalEnv ds F) (weak : Bool) (U : Nat) :
    (¬ ∃ t, F.HasType U [] t (.const (name weak) [])) ∧
    (¬ ∃ t, F.HasType U [] t (.app (.const ``Not []) (.const (name weak) []))) := by
  obtain ⟨C, model, empty, disj⟩ := extended_model V s
  have ord := s.ordered logical_ordered
  have nEq := s.extends.defeqs not_equation
  have fEq := s.extends.defeqs (formula_equation weak)
  refine ⟨Logic.no_proof_of_equations ord model empty disj weak U nEq fEq, ?_⟩
  let ρ : Values (Value V) := fun _ => sort 0
  have formed : Member (C (name weak) []) (sort 0) :=
    ForkSets.typing_sound (Γ := []) ord model trivial (ord.defEqWF fEq).1 [] (ρ := ρ) trivial
  have notDef : C ``Not [] = operations.lam (sort 0) (fun p => arrow p (C ``False [])) := model.equation nEq [] rfl
  have negated : applyFn (C ``Not []) (C (name weak) []) = neg (C (name weak) []) := by
    rw [notDef, empty]; exact beta (capture neg) formed
  rintro ⟨t, deriv⟩
  have typed := ForkSets.typing_sound (Γ := []) ord model trivial deriv [] (ρ := ρ) trivial
  change Member _ (applyFn (C ``Not []) (C (name weak) [])) at typed
  rw [negated] at typed
  have proof := Logic.terminal_truth model empty disj weak false nEq fEq
  exact of_mem_truthVal (app_mem_piV (B := fun _ => (bottom (V := V)).left) typed.left proof)

#print axioms object_propext
#print axioms choice_absent
#print axioms missing_quotient_lift
#print axioms extended_model
#print axioms independence

end Owe200.ForkSets.Primitives
