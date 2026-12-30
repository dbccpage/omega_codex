import Owe200.IndexedW
import CertifiedStream
import Lean4Lean.Theory.Meta

namespace Owe200.IndexedRule

open Lean Lean4Lean Elab Term Owe200.DeclarationBridge

deriving instance ToExpr for VConstVal

elab "treeHeader%" n:ident : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)
  let some ty := lower c.levelParams c.type | throwError "Cannot translate the header of {c.name}"
  return toExpr (⟨⟨c.levelParams.length, ty⟩, c.name⟩ : VConstVal)

def treeHeader : VConstVal := treeHeader% IndexedW.Tree
def supHeader : VConstVal := treeHeader% IndexedW.Tree.sup
def recHeader : VConstVal := treeHeader% IndexedW.Tree.rec

/-- Reify the independent statement of the two sides in the recursor's
    universe order (motive first, data second). -/
elab "treeIota%" : term => do
  let l ← getConstInfoDefn ``IndexedW.onConstructor
  let r ← getConstInfoDefn ``IndexedW.branchWithIH
  unless l.levelParams == [`u, `v] && l.levelParams == r.levelParams && l.type == r.type do
    throwError "The typed endpoints have different parameters or types"
  let ps := l.levelParams.reverse
  let some lhs := lower ps l.value | throwError "Cannot translate the constructor redex"
  let some rhs := lower ps r.value | throwError "Cannot translate the recursive branch"
  let some type := lower ps l.type | throwError "Cannot translate the common type"
  return toExpr (⟨ps.length, lhs, rhs, type⟩ : VDefEq)

def iota : VDefEq := treeIota%

/-- Peel matching lambdas and Pis, retaining all nine binder types with the
    newest first. Each type is scoped over the older entries in the list. -/
structure OpenRule where
  ctx : List VExpr
  lhs : VExpr
  rhs : VExpr
  type : VExpr

private def openTerms (ctx : List VExpr) : VExpr → VExpr → VExpr → Option OpenRule
  | .lam A l, .lam B r, .forallE C T =>
    if A = B ∧ A = C then openTerms (A :: ctx) l r T else none
  | l, r, T => some ⟨ctx, l, r, T⟩

def body : OpenRule := (openTerms [] iota.lhs iota.rhs iota.type).getD
  ⟨[], .bvar 0, .bvar 0, .bvar 0⟩

def signatureEnv : VEnv := ([treeHeader, supHeader, recHeader].foldlM addHeader ∅).getD ∅

end Owe200.IndexedRule
