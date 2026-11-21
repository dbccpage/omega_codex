import TreeRuleData
import Owe200.ForkIndexedWElimination

namespace Owe200.IndexedRule.Meaning

open Lean4Lean ForkIndexedW

/-- The nine binders are I, shapes, positions, next, motive, branch, i, s, kids.
    A child computation binds one further variable p. -/
private abbrev var := VExpr.bvar
private def apps (fn : VExpr) (args : List VExpr) := args.foldl VExpr.app fn

private def fold (depth : Nat) (index major : VExpr) : VExpr :=
  apps (.const ``IndexedW.Tree.rec [.param 0, .param 1])
    (([8,7,6,5,4,3].map fun n => var (n + depth)) ++ [index, major])

private def node : VExpr :=
  apps (.const ``IndexedW.Tree.sup [.param 1]) ([8,7,6,5,2,1,0].map var)

private def result := apps (var 4) [var 2, node]

inductive Side where | foldNode | runBranch
  deriving DecidableEq

def encode : Side → VExpr
  | .foldNode => fold 0 (var 2) node
  | .runBranch =>
    let position := apps (var 6) [var 2, var 1]
    let childIndex := apps (var 6) [var 3, var 2, var 0]
    let child := (var 1).app (var 0)
    apps (var 3) [var 2, var 1, var 0, .lam position (fold 1 childIndex child)]

def recognize (term type : VExpr) : Option Side :=
  if type ≠ result then none
  else if term = encode .foldNode then some .foldNode
  else if term = encode .runBranch then some .runBranch
  else none

theorem endpoints_recognized :
    recognize body.lhs body.type = some .foldNode ∧
    recognize body.rhs body.type = some .runBranch := ⟨rfl, rfl⟩

universe u v
variable {F : Diagram.{u}} {M : Motive.{u,v} F} {i : F.root.Index} {s : F.root.Shape i}

/-- A value over the node together with its values at both leaves. -/
structure Answer (M : Motive.{u,v} F) (kids : Children F i s) : Type (max u v) where
  root : M.root i (rootSup kids)
  leaf : (l : Bool) → M.leaf l ((F.down l).index i) ((rootSup kids).1 l)
  comm : ∀ l, M.go l i (rootSup kids) root = leaf l

noncomputable def interpret (minor : Branch M) (kids : Children F i s) : Side → Answer M kids
  | .foldNode => ⟨rootElim minor (rootSup kids), fun l => leafElim (minor.leaf l) ((rootSup kids).1 l),
      elim_restrict minor (rootSup kids)⟩
  | .runBranch =>
    let here := fun p => rootElim minor ⟨_, kids.align p⟩
    let future := fun l q => leafElim (minor.leaf l) (kids.future l q)
    let square := hypotheses_restrict minor kids.future kids.align
    ⟨minor.root i s kids.future kids.align here future square,
      fun l => minor.leaf l ((F.down l).index i) ((F.down l).shape i s) (kids.future l) (future l),
      minor.comm i s kids.future kids.align here future square⟩

/-- For every valuation of this rule, recognition of each reified native
    endpoint succeeds at its actual type and gives the same natural answer. -/
theorem native_equation_in_fork (minor : Branch M) (kids : Children F i s) :
    ∃ answer : Answer M kids,
      (recognize body.lhs body.type).map (interpret minor kids) = some answer ∧
      (recognize body.rhs body.type).map (interpret minor kids) = some answer := by
  refine ⟨interpret minor kids .foldNode, ?_, ?_⟩
  · rw [endpoints_recognized.1]; rfl
  · rw [endpoints_recognized.2]; rfl

#print axioms endpoints_recognized
#print axioms native_equation_in_fork

end Owe200.IndexedRule.Meaning
