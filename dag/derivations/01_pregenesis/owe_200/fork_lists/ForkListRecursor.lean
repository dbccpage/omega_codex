import ForkListHeaders
import ForkQuotientSound

namespace Owe200.ForkSets.Lists

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge Primitives
open Quotients (afterBinders domain consume consume_leaf)
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

def recBody : OpenTerm V where
  root ρ := run (ρ 2) (ρ 1) (ρ 0)
  leaf _ τ := runLeaf (τ 2) (τ 1) (τ 0)
  restrict i _ := by cases i <;> rfl

def recSymbol (C : Symbols (Value V)) := value C recH 5 recBody
def symbols (V : Type u) [SetTheory V] := replace (withCons V) recH (recSymbol (withCons V))
def elementLevel (vs : List Nat) := (VLevel.param 1).eval vs
def minorType := domain (afterBinders 3 recH.type)

theorem root_step (vs : List Nat) (σ : Values (Value V)) (s a t ih : Value V)
    (h : Member s (eval operations (withCons V) vs σ minorType))
    (small : Member (σ 2) (sort (elementLevel vs+1))) (ha : Member a (σ 2))
    (ht : Member t (carrier (σ 2))) (hh : Member ih (applyFn (σ 1) t)) :
    Member (stepRoot s a t ih) (applyFn (σ 1) (consValue a t)) := by
  have list := list_apply (initial V) small
  have tail : Member t (applyFn (listValue (initial V) [elementLevel vs]) (σ 2)) := list.symm ▸ ht
  have result := consume (C := withCons V) (vs := vs) (ρ := σ) (xs := [a,t,ih]) h
    (.cons ha (.cons tail (.cons hh .nil)))
  change Member (stepRoot s a t ih) (applyFn (σ 1) ([σ 2,a,t].foldl applyFn (consSymbol (withNil V) [elementLevel vs]))) at result
  rw [cons_apply small ha ht] at result
  exact result

theorem leaf_step (vs : List Nat) (i : Bool) (σ : Values V) (s a t ih : V)
    (h : s ∈ˢ eval ClassicalSets.operations (leafSymbols i (withCons V)) vs σ minorType)
    (small : σ 2 ∈ˢ univ (elementLevel vs+1)) (ha : a ∈ˢ σ 2)
    (ht : t ∈ˢ words (σ 2)) (hh : ih ∈ˢ app (σ 1) t) : stepLeaf s a t ih ∈ˢ app (σ 1) (prepend a t) := by
  have list := list_leaf (initial V) i small
  have tail : t ∈ˢ app ((listValue (initial V) [elementLevel vs]).leaf i) (σ 2) := list.symm ▸ ht
  have result := consume_leaf (C := withCons V) (vs := vs) (i := i) (τ := σ) (xs := [a,t,ih]) h
    (.cons ha (.cons tail (.cons hh .nil)))
  change stepLeaf s a t ih ∈ˢ app (σ 1) ([σ 2,a,t].foldl app ((consSymbol (withNil V) [elementLevel vs]).leaf i)) at result
  rw [cons_leaf i small ha ht] at result
  exact result

theorem rec_model (V : Type u) [SetTheory V] : Satisfies operations (symbols V) recEnv := by
  apply install_term cons_ordered (cons_model V) (h := recH) (by rfl)
  intro vs _
  constructor
  · intro ρ h
    let n := elementLevel vs
    have small : Member (ρ 4) (sort (n+1)) := h.1.1.1.1.2
    have start : Member (ρ 2) (applyFn (ρ 3) (applyFn (nilSymbol (withList V) [n]) (ρ 4))) := h.1.1.2
    have q : Member (ρ 0) (applyFn (listValue (initial V) [n]) (ρ 4)) := h.2
    rw [nil_apply _ small] at start
    rw [list_apply _ small] at q
    exact run_typed q start (fun a t ih => root_step vs (fun j => ρ (j+2)) (ρ 1) a t ih h.1.2 small)
  · intro i τ h
    let n := elementLevel vs
    have small : τ 4 ∈ˢ univ (n+1) := h.1.1.1.1.2
    have start : τ 2 ∈ˢ app (τ 3) (app ((nilSymbol (withList V) [n]).leaf i) (τ 4)) := h.1.1.2
    have q : τ 0 ∈ˢ app ((listValue (initial V) [n]).leaf i) (τ 4) := h.2
    rw [nil_leaf _ i small] at start
    rw [list_leaf _ i small] at q
    exact leaf_run_typed q start (fun a t ih => leaf_step vs i (fun j => τ (j+2)) (τ 1) a t ih h.1.2 small)

#print axioms root_step
#print axioms leaf_step
#print axioms rec_model

end
end Owe200.ForkSets.Lists
