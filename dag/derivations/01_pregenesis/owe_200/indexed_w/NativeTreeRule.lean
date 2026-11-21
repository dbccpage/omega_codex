import TreeRuleData
import TargetEnvironment

namespace Owe200.IndexedRule.Native

open Lean Lean4Lean Owe200.DeclarationBridge Owe200.TargetEnvironment Owe200.CorrectedHost

private def matchesHeader (c : ConstantInfo) (header : VConstVal) : Bool :=
  c.name == header.name && c.levelParams.length == header.uvars &&
    decide (lower c.levelParams c.type = some header.type)

/-- Open all binders at fresh free variables in the native expressions.
    Each domain must agree on all three sides before it enters the telescope. -/
private def observeOpen (env : Environment) (levels : List Name)
    (ctx : List Binding) (count : Nat) (l r T : Expr) : Bool :=
  match count, l, r, T with
  | n+1, .lam _ A l _, .lam _ B r _, .forallE _ C T _ =>
    let id : FVarId := ⟨Name.num `arg n⟩
    let x := Expr.fvar id
    A == B && A == C && observeOpen env levels (ctx ++ [⟨id, A, none⟩]) n
      (l.instantiate1 x) (r.instantiate1 x) (T.instantiate1 x)
  | 0, l, r, T => observes env levels ctx l r T
  | _, _, _, _ => false

run_cmd do
  unless correctVersion do throwError "Expected corrected Lean 4.33.1"
  let src ← getConstInfoInduct ``IndexedW.Tree
  let ctor ← getConstInfoCtor ``IndexedW.Tree.sup
  let l ← getConstInfoDefn ``IndexedW.onConstructor
  let r ← getConstInfoDefn ``IndexedW.branchWithIH
  let family : InductiveType := ⟨src.name, src.type, [⟨ctor.name, ctor.type⟩]⟩
  let ds := [Declaration.inductDecl src.levelParams src.numParams [family] src.isUnsafe,
    .defnDecl l, .defnDecl r]
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.header.trustLevel == 0 && seed.constants.toList.isEmpty && !seed.quotInit do
    throwError "Expected an empty kernel environment at trust zero"
  let some kernel := replay seed ds | throwError "Failed to install the tree and its two branch terms"
  let some (.inductInfo tree) := kernel.find? src.name | throwError "Missing tree"
  let some (.ctorInfo sup) := kernel.find? ctor.name | throwError "Missing constructor"
  let some (.recInfo recursor) := kernel.find? ``IndexedW.Tree.rec | throwError "Missing recursor"
  let [rule] := recursor.rules | throwError "Expected one computation rule"
  unless tree.all == [src.name] && tree.ctors == [ctor.name] && tree.isRec && tree.isReflexive &&
      tree.numNested == 0 && tree.numParams == 4 && tree.numIndices == 1 &&
      sup.induct == src.name && sup.cidx == 0 && sup.numParams == 4 && sup.numFields == 3 &&
      recursor.all == [src.name] && recursor.numParams == 4 && recursor.numIndices == 1 &&
      recursor.numMotives == 1 && recursor.numMinors == 1 && !recursor.k &&
      rule.ctor == ctor.name && rule.nfields == 3 do
    throwError "Unexpected inductive, constructor or recursor metadata"
  unless matchesHeader (.inductInfo tree) treeHeader && matchesHeader (.ctorInfo sup) supHeader &&
      matchesHeader (.recInfo recursor) recHeader do
    throwError "Native type, constructor or recursor signature differs from the typed environment"
  unless tree.levelParams == [`u] && sup.levelParams == [`u] &&
      recursor.levelParams == [`u_1, `u] && l.levelParams == [`u, `v] && r.levelParams == l.levelParams do
    throwError "Unexpected universe parameter order"
  unless lower recursor.levelParams rule.rhs = some iota.rhs do
    throwError "Stored recursive computation differs from the independent branch"
  unless lower l.levelParams.reverse l.value = some iota.lhs &&
      lower l.levelParams.reverse l.type = some iota.type do
    throwError "Native redex or motive type differs from the typed equation"
  unless observes (.ofKernelEnv kernel) l.levelParams [] l.value r.value l.type &&
      observeOpen (.ofKernelEnv kernel) l.levelParams [] 9 l.value r.value l.type do
    throwError "Kernel rejected the closed or open typed constructor conversion"
  logInfo "Trust-zero replay installed the indexed tree and both conversion endpoints"
  logInfo "Three translated headers and the stored recursive RHS match the typed rule"
  logInfo "Corrected Lean accepted the closed equation and its open nine-binder judgment"

end Owe200.IndexedRule.Native
