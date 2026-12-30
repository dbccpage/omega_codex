import ForkDisjunction
import ForkDeclarations
import FivePrinciples
import Lean4Lean.Theory.Meta

namespace Owe200.ForkSets.Logic

open Lean Lean4Lean Owe200.CoreModel Owe200.DeclarationBridge Owe200.PublishedPrinciples

private def add (E : VEnv) (n : Name) (A : VExpr) := (E.addConst n ⟨0,A⟩).getD .empty
private def afterFalse := add .empty ``False (.sort .zero)
private def afterOr := add afterFalse ``Or vexpr(Prop → Prop → Prop)
private def afterLeft := add afterOr ``Or.inl vexpr(∀ p q : Prop, p → p ∨ q)
def basis := add afterLeft ``Or.inr vexpr(∀ p q : Prop, q → p ∨ q)

def formers : List Declaration := [sourceDecl% False, sourceDecl% Or]

theorem headers_match : addHeaders .empty formers = some basis := by rfl
theorem basis_ordered : basis.Ordered := addHeaders_ordered .empty headers_match

universe u
open ConLeche
variable (V : Type u) [SetTheory V]

noncomputable def symbols : Symbols (Value V) := fun n _ =>
  if n = ``False then bottom else if n = ``Or then disjunction else point

theorem basis_meaning : Satisfies operations (symbols V) basis := by
  have start : Satisfies operations (symbols V) .empty := ⟨nofun, nofun⟩
  have f := start.add_header (name := ``False) (ci := ⟨0,.sort .zero⟩) (F := afterFalse) rfl
    (fun _ _ => prop_small False False False)
  have o := f.add_header (name := ``Or) (ci := ⟨0,vexpr(Prop → Prop → Prop)⟩) (F := afterOr) rfl
    (fun _ _ => disjunction_typed)
  have left := o.add_header (name := ``Or.inl) (ci := ⟨0,vexpr(∀ p q : Prop, p → p ∨ q)⟩) (F := afterLeft) rfl
    (fun _ _ => injections false)
  exact left.add_header (name := ``Or.inr) (ci := ⟨0,vexpr(∀ p q : Prop, q → p ∨ q)⟩) (F := basis) rfl
    (fun _ _ => injections true)

def definitions : List Declaration := [sourceDecl% Not, sourceDecl% WitnessedDifference.LocatedCellPrices.EM,
  sourceDecl% WitnessedDifference.ApartnessSchemaPrices.WLEM]
def namedEnv := (build basis definitions).getD .empty
theorem source_definitions : build basis definitions = some namedEnv := by rfl
theorem named_ordered : namedEnv.Ordered := (certified_stream source_definitions).ordered basis_ordered

def name : Bool → Name
  | false => ``WitnessedDifference.LocatedCellPrices.EM
  | true => ``WitnessedDifference.ApartnessSchemaPrices.WLEM

def instanceBody : Bool → VExpr
  | false => .app (.app (.const ``Or []) (.bvar 0)) (.app (.const ``Not []) (.bvar 0))
  | true =>
    let n := VExpr.app (.const ``Not []) (.bvar 0)
    .app (.app (.const ``Or []) n) (.app (.const ``Not []) n)

def equation (n : Name) (value type : VExpr) : VDefEq := ⟨0, .const n [], value, type⟩

theorem negation_equation : namedEnv.defeqs (equation ``Not vexpr(fun p : Prop => p → False) vexpr(Prop → Prop)) :=
  Or.inr (Or.inr (Or.inl rfl))

theorem named_equation (weak : Bool) :
    namedEnv.defeqs (equation (name weak) (.forallE (.sort .zero) (instanceBody weak)) (.sort .zero)) := by
  cases weak
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- All ordinary extensions preserve these denotations. New constants may
    depend on any earlier declaration in the basis or extension. -/
theorem extended_meaning {F ds} (s : Stream namedEnv ds F) :
    ∃ C : Symbols (Value V), Satisfies operations C F ∧ C ``False [] = bottom ∧ C ``Or [] = disjunction := by
  have built := certified_stream source_definitions
  obtain ⟨C, baseModel, old⟩ := ForkSets.stream_meaning basis_ordered (basis_meaning V) built
  obtain ⟨C', finalModel, keep⟩ := ForkSets.stream_meaning named_ordered baseModel s
  have falseHeader : basis.contains ``False := ⟨_, rfl⟩
  have orHeader : basis.contains ``Or := ⟨_, rfl⟩
  have conserved (n : Name) (hn : basis.contains n) : C' n [] = symbols V n [] := by
    obtain ⟨ci, found⟩ := hn
    exact (keep n ⟨ci, built.extends.constants found⟩ []).trans (old n ⟨ci,found⟩ [])
  exact ⟨C', finalModel, conserved _ falseHeader, conserved _ orHeader⟩

#print axioms headers_match
#print axioms basis_meaning
#print axioms source_definitions
#print axioms named_equation
#print axioms extended_meaning

end Owe200.ForkSets.Logic
