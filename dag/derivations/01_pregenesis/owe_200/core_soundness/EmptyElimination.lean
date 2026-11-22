import EmptyProposition
import ForkAbstraction
import Owe200.AssemblyFamilies

namespace Owe200.CoreModel.EmptyElimination

open Lean Lean4Lean Owe200.DeclarationBridge

def domain (n : Name) := VExpr.const n []
def motive (n : Name) := VExpr.forallE (domain n) (.sort (.param 0))
def result (n : Name) := VExpr.forallE (domain n) (.app (.bvar 1) (.bvar 0))
def signature (n : Name) := VExpr.forallE (motive n) (result n)

/-- This body supplies a semantic value only. Its innermost binder ranges
    over an empty domain, so its assigned value is never used at an element. -/
private def semanticBody (n : Name) := VExpr.lam (motive n) (.lam (domain n) (.sort .zero))

variable {D : Type u} {M : Operations D} (C : Symbols D)

/-- Dependent elimination into an arbitrary motive universe. The model
    laws and the uninhabited domain suffice even when the motive is data. -/
theorem meaning (laws : Laws M) (n : Name) (vs : List Nat) (ρ : Values D)
    (type : M.mem (C n []) (M.sort 0)) (empty : ∀ x, ¬ M.mem x (C n [])) :
    M.mem (eval M C vs ρ (semanticBody n)) (eval M C vs ρ (signature n)) := by
  apply laws.intro (j := Lean.Nat.imax 0 ((VLevel.param 0).eval vs))
      (body_presented M C (.lam (domain n) (.sort .zero)) vs ρ) (body_presented M C (result n) vs ρ)
  · intro f _
    exact laws.intro (j := (VLevel.param 0).eval vs)
      (body_presented M C (.sort .zero) vs (push f ρ))
      (body_presented M C (.app (.bvar 1) (.bvar 0)) vs (push f ρ))
      (fun x hx => (empty x hx).elim) (fun x hx => (empty x hx).elim)
  · intro f _
    exact laws.formation (body_presented M C (.app (.bvar 1) (.bvar 0)) vs (push f ρ)) type
      (fun x hx => (empty x hx).elim)

def recursorHeader : VConstVal := ⟨⟨1, signature ``False⟩, ``False.rec⟩
def base : VEnv := (addHeader EmptyProposition.base recursorHeader).getD .empty

theorem header_checked : addHeader EmptyProposition.base recursorHeader = some base := by rfl
theorem header_added : EmptyProposition.base.addConst ``False.rec recursorHeader.toVConstant = some base := by rfl
theorem ordered : base.Ordered := addHeader_ordered EmptyProposition.ordered header_checked

/-- Congruence of the two native eliminator arguments, at the dependent
    result indexed by the left motive and left major premise. -/
theorem dependent_conversion {F : VEnv} (extendsBase : base ≤ F) {U Γ l m m' z z'}
    (scope : l.WF U)
    (motives : F.IsDefEq U Γ m m' (.forallE (domain ``False) (.sort l)))
    (majors : F.IsDefEq U Γ z z' (domain ``False)) :
    F.IsDefEq U Γ (.app (.app (.const ``False.rec [l]) m) z)
      (.app (.app (.const ``False.rec [l]) m') z') (.app m z) := by
  have found : F.constants ``False.rec = some recursorHeader.toVConstant := extendsBase.constants rfl
  have recursor := VEnv.HasType.const (Γ := Γ) found (ls := [l]) (by simpa using scope) rfl
  change F.HasType U Γ _ (.forallE (.forallE (domain ``False) (.sort l)) (result ``False)) at recursor
  have applied := VEnv.IsDefEq.appDF recursor motives
  have fn : F.IsDefEq U Γ (.app (.const ``False.rec [l]) m) (.app (.const ``False.rec [l]) m')
      (.forallE (domain ``False) (.app m.lift (.bvar 0))) := by
    simpa [result, domain, VExpr.inst] using applied
  simpa [VExpr.inst, VExpr.inst_lift] using VEnv.IsDefEq.appDF fn majors

private def symbols (M : Operations D) (C : Symbols D) : Symbols D := fun n vs =>
  if n = ``False.rec then eval M C vs (fun _ => M.sort 0) (semanticBody ``False) else C n vs

theorem realized (laws : Laws M) (model : Satisfies M C EmptyProposition.base)
    (empty : ∀ x, ¬ M.mem x (C ``False [])) : Satisfies M (symbols M C) base := by
  have same : Agrees EmptyProposition.base C (symbols M C) := by
    intro n ⟨ci, found⟩ vs
    have fresh : n ≠ ``False.rec := fun eq => by subst n; cases found
    exact if_neg fresh
  have old := model.change EmptyProposition.ordered same
  apply old.add_header header_added
  intro vs _
  have type : M.mem (C ``False []) (M.sort 0) := model.header (n := ``False) (ci := ⟨0, .sort .zero⟩) rfl [] rfl
  have known : Supported EmptyProposition.base (domain ``False) := ⟨_, rfl⟩
  have support : Supported EmptyProposition.base (signature ``False) :=
    ⟨⟨known, trivial⟩, known, trivial, trivial⟩
  change M.mem (symbols M C ``False.rec vs) (eval M (symbols M C) vs _ (signature ``False))
  rw [eval_symbols same vs _ support]
  exact meaning C laws ``False vs (fun _ => M.sort 0) type empty

/-- Even after installing the actual empty eliminator, every ordinary
    declaration extension conserves the emptiness of False. -/
theorem no_false (V : Type u) [ConLeche.SetTheory V] {F ds U} (stream : Stream base ds F) :
    ¬ ∃ p, F.HasType U [] p (.const ``False []) := by
  open ConLeche.SetTheory ClassicalSets in
  obtain ⟨C', model, agree⟩ := stream_meaning laws ordered
    (realized (EmptyProposition.symbols V) laws (EmptyProposition.realized V) not_mem_empty) stream
  rintro ⟨p, proof⟩
  have member := typing_sound (Γ := []) ClassicalSets.laws (stream.ordered ordered) model trivial proof []
    (ρ := fun _ => ConLeche.SetTheory.empty) trivial
  change ConLeche.SetTheory.Mem _ (C' ``False []) at member
  rw [agree ``False ⟨_, rfl⟩ []] at member
  exact ConLeche.SetTheory.not_mem_empty _ member

namespace Diagrams
open Owe200.ForkPi

def empty {Γ : Ctx.{v}} : Ty.{v,0} Γ := ⟨fun _ => False, fun _ _ => False, fun _ _ h => h⟩

def eliminate {Γ : Ctx.{v}} (B : Fam.{w,v,0} (empty (Γ := Γ))) : Body B :=
  ⟨fun _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim⟩

theorem unique {Γ : Ctx.{v}} (B : Fam.{w,v,0} (empty (Γ := Γ))) (b : Body B) : b = eliminate B := by
  cases b with
  | mk here leaves comm =>
    have h : here = (eliminate B).root := funext fun _ => funext fun h => h.elim
    have l : leaves = (eliminate B).leaf := funext fun _ => funext fun _ => funext fun h => h.elim
    cases h; cases l; rfl

end Diagrams

namespace Tracked
open Owe200.Assembly

def empty : Obj := ⟨Empty, fun _ _ => False, fun x => nomatch x⟩

def eliminate (Γ : Obj.{v}) (B : (γ : Γ.El) → empty.El → Obj.{w}) : Body Γ (fun _ => empty) B :=
  ⟨fun x => Empty.elim x.2, ⟨.identity, fun x => Empty.elim x.2⟩⟩

theorem unique (Γ : Obj.{v}) (B : (γ : Γ.El) → empty.El → Obj.{w}) (b : Body Γ (fun _ => empty) B) :
    b = eliminate Γ B := Section.ext (fun x => Empty.elim x.2)

end Tracked

#print axioms meaning
#print axioms header_checked
#print axioms ordered
#print axioms dependent_conversion
#print axioms realized
#print axioms no_false
#print axioms Diagrams.eliminate
#print axioms Diagrams.unique
#print axioms Tracked.eliminate
#print axioms Tracked.unique

end Owe200.CoreModel.EmptyElimination
