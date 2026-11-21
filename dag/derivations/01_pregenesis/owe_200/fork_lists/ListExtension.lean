import ForkListComputations
import CompatibleEnvironments
import QuotientIndependence
import ListForward

namespace Owe200.ForkSets.Lists

open Lean Lean4Lean ConLeche Owe200.CoreModel Owe200.DeclarationBridge
open Owe200.CoreModel.Environments (join)
universe u
set_option maxRecDepth 32768

structure Fresh (E : VEnv) : Prop where
  list : E.constants ``List = none
  nil : E.constants ``List.nil = none
  cons : E.constants ``List.cons = none
  recursor : E.constants ``List.rec = none

private theorem entries (n : Name) :
    library.constants n = (if ``List.rec = n then some recH.toVConstant else
      if ``List.cons = n then some consH.toVConstant else if ``List.nil = n then some nilH.toVConstant else
      if ``List = n then some listH.toVConstant else none) := rfl

theorem fresh_absent {E : VEnv} (fresh : Fresh E) {n} (used : library.contains n) : E.constants n = none := by
  obtain ⟨ci,h⟩ := used
  rw [entries] at h
  split at h
  · rename_i eq; exact eq ▸ fresh.recursor
  split at h
  · rename_i eq; exact eq ▸ fresh.cons
  split at h
  · rename_i eq; exact eq ▸ fresh.nil
  split at h
  · rename_i eq; exact eq ▸ fresh.list
  contradiction

theorem extend (V : Type u) [SetTheory V] {E : VEnv} {C : Symbols (Value V)}
    (ord : E.Ordered) (model : Satisfies operations C E) (fresh : Fresh E) :
    (join E library).Ordered ∧ E ≤ join E library ∧ library ≤ join E library ∧
    ∃ D, Satisfies operations D (join E library) ∧ Agrees E C D ∧ Agrees library (symbols V) D := by
  have disjoint (n : Name) (a : E.contains n) (b : library.contains n) : False := by
    obtain ⟨v,h⟩ := a
    rw [fresh_absent fresh b] at h; contradiction
  have ok : Environments.Compatible E library := fun {n a b} x y => (disjoint n ⟨a,x⟩ ⟨b,y⟩).elim
  have agree : Environments.agreeOnShared E library C (symbols V) := fun n a b => (disjoint n a b).elim
  exact ⟨Environments.ordered ord library_ordered ok,Environments.left_le ok,Environments.right_le _ _,
    _,Environments.realizes ord library_ordered model (library_model V) agree⟩

def combined := join Quotients.logical library

private theorem logical_fresh : Fresh Quotients.logical := ⟨rfl,rfl,rfl,rfl⟩

/-- The same certificate supplies old and new symbols' meanings, and it remains
    applicable after any finite checked stream of ordinary declarations. -/
theorem interpreted (V : Type u) [SetTheory V] {F ds} (s : Stream combined ds F) :
    F.Ordered ∧ Quotients.logical ≤ F ∧ library ≤ F ∧ ∃ D : Symbols (Value V),
      Satisfies operations D F ∧ Agrees Quotients.computationEnv (Quotients.withLift V) D ∧
      Agrees library (symbols V) D := by
  obtain ⟨base,ok,same⟩ := Quotients.extended V (.nil : Stream Quotients.logical [] Quotients.logical)
  obtain ⟨ord,baseLE,libLE,C,model,left,right⟩ := extend V Quotients.logical_ordered ok logical_fresh
  obtain ⟨D,final,after⟩ := ForkSets.stream_meaning ord model s
  refine ⟨s.ordered ord,baseLE.trans s.extends,libLE.trans s.extends,D,final,?_,?_⟩
  · rintro n ⟨ci,old⟩ vs
    have found := (certified_stream Quotients.built).extends.constants old
    exact (after n ⟨ci,baseLE.constants found⟩ vs).trans ((left n ⟨ci,found⟩ vs).trans (same n ⟨ci,old⟩ vs))
  · rintro n ⟨ci,found⟩ vs
    exact (after n ⟨ci,libLE.constants found⟩ vs).trans (right n ⟨ci,found⟩ vs)

theorem independence (V : Type u) [SetTheory V] {F ds} (s : Stream combined ds F) (w : Bool) (U : Nat) :
    (¬ ∃ t, F.HasType U [] t (.const (Logic.name w) [])) ∧
    (¬ ∃ t, F.HasType U [] t (.app (.const ``Not []) (.const (Logic.name w) []))) := by
  obtain ⟨ord,base,_,C,model,old,_⟩ := interpreted V s
  apply Quotients.independence_of_equations ord model (old ``False ⟨_,rfl⟩ []) (old ``Or ⟨_,rfl⟩ []) w U
  · exact base.defeqs (Or.inr (Or.inr (Or.inl rfl)))
  · apply base.defeqs
    cases w
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

#print axioms extend
#print axioms interpreted
#print axioms independence

end Owe200.ForkSets.Lists
