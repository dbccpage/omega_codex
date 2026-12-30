import TargetEnvironment
import CertifiedStream
import Lean4Lean.Std.ToExpr
import WitnessedDifference.PointingExtraction
import WitnessedDifference.ApartnessSchemaPrices

namespace Owe200.PublishedPrinciples

open Lean Lean4Lean Elab Term Owe200.DeclarationBridge Owe200.TargetEnvironment

deriving instance ToExpr for ReducibilityHints
deriving instance ToExpr for DefinitionSafety
deriving instance ToExpr for ConstantVal
deriving instance ToExpr for AxiomVal
deriving instance ToExpr for DefinitionVal
deriving instance ToExpr for TheoremVal
deriving instance ToExpr for OpaqueVal
deriving instance ToExpr for Constructor
deriving instance ToExpr for InductiveType
deriving instance ToExpr for Declaration

/-- Quote the inputs to declaration checking. Constructors come from the
    same imported module as the inductive type, and are installed by the kernel. -/
private def declarationFor (n : Name) : TermElabM Declaration := do
  match ← getConstInfo n with
  | .axiomInfo v => return .axiomDecl v
  | .defnInfo v => return .defnDecl v
  | .thmInfo v => return .thmDecl v
  | .opaqueInfo v => return .opaqueDecl v
  | .inductInfo v =>
    let types ← v.all.mapM fun k => do
      let t ← getConstInfoInduct k
      let constructors ← t.ctors.mapM fun name => do
        let c ← getConstInfoCtor name
        return ({name, type := c.type} : Constructor)
      return ({name := k, type := t.type, ctors := constructors} : InductiveType)
    return .inductDecl v.levelParams v.numParams types v.isUnsafe
  | _ => throwError "Expected an input declaration for {n}"

elab "sourceDecl%" n:ident : term => do
  return toExpr (← declarationFor (← realizeGlobalConstNoOverloadWithInfo n))

def formers : List Declaration :=
  [sourceDecl% Eq, sourceDecl% Iff, sourceDecl% False, sourceDecl% Or, sourceDecl% Exists, sourceDecl% Bool]

def principles : List Declaration :=
  [sourceDecl% WitnessedDifference.LocatedCellPrices.EM,
   sourceDecl% WitnessedDifference.ApartnessSchemaPrices.WLEM,
   sourceDecl% WitnessedDifference.LocatedCellPrices.BoolComp,
   sourceDecl% WitnessedDifference.LocatedCellPrices.UniqueChoiceBool,
   sourceDecl% WitnessedDifference.PointingExtraction.UniqueChoice]

def bodies : List Declaration := sourceDecl% Not :: principles

def headerEnv : VEnv := (addHeaders .empty formers).getD .empty
def formulaEnv : VEnv := (build headerEnv bodies).getD .empty

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem headers_built : addHeaders .empty formers = some headerEnv := by rfl

theorem bodies_built : build headerEnv bodies = some formulaEnv := by rfl

theorem environment_ordered : formulaEnv.Ordered :=
  (certified_stream bodies_built).ordered (addHeaders_ordered .empty headers_built)

private def formulaEntry (d : Declaration) : Bool :=
  (read d).any fun e =>
    decide (e.mode = .definition ∧ e.val.uvars = 0 ∧ e.val.type = .sort .zero)

private theorem entries_checked : principles.all formulaEntry = true := by rfl

/-- Each source body translates to a proposition. Its named constant unfolds
    to that body at Prop in the same checked environment. -/
theorem five_typed_unfoldings (d : Declaration) (mem : d ∈ principles) :
    ∃ e, read d = some e ∧ e.val.uvars = 0 ∧
      formulaEnv.HasType 0 [] e.val.value (.sort .zero) ∧
      formulaEnv.IsDefEq 0 [] (.const e.val.name []) e.val.value (.sort .zero) := by
  have ok := List.all_eq_true.mp entries_checked d mem
  obtain ⟨e, parsed, mode, arity, ty⟩ : ∃ e, read d = some e ∧ e.mode = .definition ∧
      e.val.uvars = 0 ∧ e.val.type = .sort .zero := by
    cases parsed : read d with
    | none => simp [formulaEntry, parsed] at ok
    | some e => exact ⟨e, rfl, by simpa [formulaEntry, parsed] using ok⟩
  have inside : d ∈ bodies := List.mem_cons_of_mem _ mem
  have stream := certified_stream bodies_built
  have body := stream.body_typed inside parsed
  have eq := stream.unfolds inside parsed mode 0 [] [] (by simp) (by simp [arity])
  have valueScope := (VEnv.IsDefEq.levelWF (Γ := []) body trivial).1
  have unchanged : e.val.value.instL [] = e.val.value := by
    simpa [arity, VLevel.params] using valueScope.instL_id
  exact ⟨e, parsed, arity, by simpa [arity, ty] using body, by simpa [ty, unchanged, VExpr.instL, VLevel.inst] using eq⟩

#print axioms headers_built
#print axioms bodies_built
#print axioms environment_ordered
#print axioms five_typed_unfoldings

end Owe200.PublishedPrinciples
