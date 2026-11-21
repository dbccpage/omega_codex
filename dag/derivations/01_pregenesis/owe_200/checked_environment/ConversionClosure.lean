import TargetEnvironment
import OrdinaryDeclarations

namespace Owe200.TargetEnvironment

open Lean Lean4Lean
open Owe200.CorrectedHost (Binding)

/-- Typed equational consequences of successful observations in one fixed
    source context. Conversion of the assigned type has its own sort premise. -/
inductive Conversion (seed : Kernel.Environment) (ds : List Declaration) (levels : List Name)
    (ctx : List Binding) : Expr → Expr → Expr → Prop where
  | observed : Judgment seed ds levels ctx t u A → Conversion seed ds levels ctx t u A
  | symm : Conversion seed ds levels ctx t u A → Conversion seed ds levels ctx u t A
  | trans : Conversion seed ds levels ctx t u A → Conversion seed ds levels ctx u v A →
      Conversion seed ds levels ctx t v A
  | convert : Conversion seed ds levels ctx A B (.sort l) → Conversion seed ds levels ctx t u A →
      Conversion seed ds levels ctx t u B

def Translated (lower : Expr → Option VExpr) (E : VEnv) (U : Nat) (Γ : List VExpr) (t u A : Expr) : Prop :=
  ∃ x y T, lower t = some x ∧ lower u = some y ∧ lower A = some T ∧ E.IsDefEq U Γ x y T

theorem core_lower_sort {ps l T} (h : Owe200.DeclarationBridge.lower ps (.sort l) = some T) :
    ∃ k, T = .sort k := by
  simp [Owe200.DeclarationBridge.lower] at h
  obtain ⟨k, _, rfl⟩ := h
  exact ⟨k, rfl⟩

theorem conversion_forward {seed ds levels ctx lower E U Γ t u A}
    (sorts : ∀ {l T}, lower (.sort l) = some T → ∃ k, T = VExpr.sort k)
    (observation : ∀ {x y T}, Judgment seed ds levels ctx x y T → Translated lower E U Γ x y T)
    (h : Conversion seed ds levels ctx t u A) : Translated lower E U Γ t u A := by
  induction h with
  | observed base => exact observation base
  | symm _ ih =>
    obtain ⟨x,y,T,hx,hy,hT,eq⟩ := ih
    exact ⟨y,x,T,hy,hx,hT,eq.symm⟩
  | trans _ _ first second =>
    obtain ⟨x,y,T,hx,hy,hT,eq⟩ := first
    obtain ⟨_,z,_,hy',hz,hT',eq'⟩ := second
    cases Option.some.inj (hy.symm.trans hy')
    cases Option.some.inj (hT.symm.trans hT')
    exact ⟨x,z,T,hx,hz,hT,eq.trans eq'⟩
  | convert _ _ types terms =>
    obtain ⟨T,S,K,hT,hS,hK,typeEq⟩ := types
    obtain ⟨_,rfl⟩ := sorts hK
    obtain ⟨x,y,_,hx,hy,hT',eq⟩ := terms
    cases Option.some.inj (hT.symm.trans hT')
    exact ⟨x,y,S,hx,hy,hS,.defeqDF typeEq eq⟩

/-- The valuation and universe assignment are fixed when eval is supplied.
    Both endpoints must denote the same member of the denoted type. -/
def Valid {D : Type v} (eval : Expr → Option D) (member : D → D → Prop) (t u A : Expr) : Prop :=
  ∃ x T, eval t = some x ∧ eval u = some x ∧ eval A = some T ∧ member x T

theorem conversion_sound {D : Type v} {eval : Expr → Option D} {member : D → D → Prop}
    {seed ds levels ctx t u A}
    (observation : ∀ {x y T}, Judgment seed ds levels ctx x y T → Valid eval member x y T)
    (h : Conversion seed ds levels ctx t u A) : Valid eval member t u A := by
  induction h with
  | observed base => exact observation base
  | symm _ ih =>
    obtain ⟨x,T,hx,hy,hT,ok⟩ := ih
    exact ⟨x,T,hy,hx,hT,ok⟩
  | trans _ _ first second =>
    obtain ⟨x,T,hx,hy,hT,ok⟩ := first
    obtain ⟨_,_,hy',hz,_,_⟩ := second
    cases Option.some.inj (hy.symm.trans hy')
    exact ⟨x,T,hx,hz,hT,ok⟩
  | convert _ _ types terms =>
    obtain ⟨T,_,hA,hB,_,_⟩ := types
    obtain ⟨x,_,hx,hy,hA',ok⟩ := terms
    cases Option.some.inj (hA.symm.trans hA')
    exact ⟨x,T,hx,hy,hB,ok⟩

#print axioms core_lower_sort
#print axioms conversion_forward
#print axioms conversion_sound

end Owe200.TargetEnvironment
