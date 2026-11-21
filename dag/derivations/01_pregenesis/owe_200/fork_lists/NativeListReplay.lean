import ListExtension
import FiniteNameSupport

namespace Owe200.ForkSets.Lists.Native

open Lean Lean4Lean Owe200.CoreModel.Source Owe200.DeclarationBridge Owe200.CorrectedHost Owe200.TargetEnvironment

private def checkedOpen (env : Environment) (ps : List Name) (k : Computation) (levels : Nat → Level) :
    Nat → Expr → Expr → Expr → List Binding → LocalContext → List Expr → Bool
  | n+1, .lam _ A l _, .lam _ B r _, .forallE _ C T _, bindings, ctx, xs =>
    let id : FVarId := ⟨Name.num `argument n⟩
    let x := Expr.fvar id
    A == B && A == C && checkedOpen env ps k levels n (l.instantiate1 x) (r.instantiate1 x) (T.instantiate1 x)
      (bindings ++ [⟨id,A,none⟩]) (ctx.mkLocalDecl id id.name A) (x::xs)
  | 0, l, r, T, bindings, ctx, xs =>
    let args i := xs[i]?.getD (.bvar i)
    k.endpoints.lhs.native levels args == l && k.endpoints.rhs.native levels args == r &&
      k.endpoints.type.native levels args == T && observes env ps bindings l r T &&
      (Kernel.whnf env ctx l).toOption == some r
  | _, _, _, _, _, _, _ => false

private def header (kernel : Kernel.Environment) (h : VConstVal) : Bool := Id.run do
  let some c := kernel.find? h.name | return false
  let t := mkConst h.name (c.levelParams.map .param)
  return c.levelParams.length == h.uvars && decide (lower c.levelParams c.type = some h.type) &&
    observes (.ofKernelEnv kernel) c.levelParams [] t t c.type

run_cmd do
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.constants.toList.isEmpty && !seed.quotInit && seed.header.trustLevel == 0 do
    throwError "Expected an empty trust-zero kernel"
  let start := Logic.formers ++ [sourceDecl% Eq, sourceDecl% Iff, sourceDecl% propext]
  let some base := replay seed start | throwError "Native equality and biconditional declarations failed"
  let some q := step base .quotDecl | throwError "Native quotient initialization failed"
  unless q.quotInit && !base.quotInit && (base.find? ``Quot.lift).isNone do throwError "Unexpected quotient boundary"
  let some both := step q (sourceDecl% Quot.sound) | throwError "Native quotient soundness declaration failed"
  let some native := replay both Logic.definitions | throwError "Native logical definitions failed"
  let some lists := step native (sourceDecl% List) | throwError "The permitted list declaration failed"
  let some (.inductInfo ind) := lists.find? ``List | throwError "Missing native list inductive"
  unless (native.find? ``List.rec).isNone && ind.ctors == [``List.nil,``List.cons] &&
      ind.numParams == 1 && ind.numIndices == 0 && !ind.isUnsafe do throwError "Unexpected native inductive shape"
  for h in [listH,nilH,consH,recH] do
    unless header lists h do throwError "List header or native typing differs for {h.name}"
  let some (.recInfo recursor) := lists.find? ``List.rec | throwError "Missing generated list recursor"
  unless !recursor.k && recursor.numParams == 1 && recursor.numMotives == 1 && recursor.numMinors == 2 &&
      recursor.numIndices == 0 && !recursor.isUnsafe do throwError "Unexpected native recursor metadata"
  let [onNil,onCons] := recursor.rules | throwError "Expected the two list constructor rules"
  unless onNil.ctor == ``List.nil && onNil.nfields == 0 && onCons.ctor == ``List.cons && onCons.nfields == 2 &&
      decide (lower recursor.levelParams onNil.rhs = some nilRule.rhs) &&
      decide (lower recursor.levelParams onCons.rhs = some consRule.rhs) do
    throwError "The kernel-generated RHS telescope or recursive argument differs"
  logInfo "All four native list signatures and the generated recursor metadata matched, including both stored branch bodies"
  for n in [``propext,``Quot.sound] do
    let some (.axiomInfo ax) := lists.find? n | throwError "Missing permitted axiom {n}"
    unless primitive ax do throwError "The axiom signature or policy differs for {n}"
  unless (lists.find? ``Classical.choice).isNone && (lists.find? ``sorryAx).isNone do
    throwError "The source environment contains a disallowed declaration"
  logInfo "The list extension retained both permitted object axioms with their standard signatures"
  let env := Environment.ofKernelEnv lists
  for (k,l,r,ps) in [(Computation.nil,``nilRedex,``nilBranch,[`v,`u]),(.cons,``consRedex,``consBranch,[`v,`u])] do
    let a ← getConstInfoDefn l
    let b ← getConstInfoDefn r
    let levels i := (ps.map Level.param)[i]?.getD .zero
    unless a.type == b.type && decide (lower ps a.value = some k.rule.lhs) && decide (lower ps b.value = some k.rule.rhs) &&
        decide (lower ps a.type = some k.rule.type) && observes env ps [] a.value b.value a.type &&
        checkedOpen env ps k levels k.binders a.value b.value a.type [] {} [] do
      throwError "The native list syntax, typed equality or open weak-head reduct differs for {l}"
    logInfo m!"{l}: closed and open typed conversion, both endpoints, the assigned type and open weak-head reduction matched"
  for k in [false,true] do
    let n := Logic.name k
    let some (.defnInfo d) := lists.find? n | throwError "Missing published principle"
    unless decide (lower [] d.value = some (.forallE (.sort .zero) (Logic.instanceBody k))) &&
        observes env [] [] (mkConst n) d.value (mkSort 0) &&
        observes env [] [] (mkApp (mkConst ``Not) (mkConst n))
          (mkForall .anonymous .default (mkConst n) (mkConst ``False)) (mkSort 0) do
      throwError "The named statement or its negation differs"
  logInfo "Both published statements and their object negations retained their typed unfoldings with List.rec installed"

  for k in [0,37] do
    let d := CoreModel.Environments.sample k
    let n := CoreModel.Environments.familyName k "Alias"
    let some result := step lists d | throwError "Fresh safe alias failed"
    unless (lists.find? n).isNone && observes (.ofKernelEnv result) [] [] (mkConst n) (mkSort 0) (mkSort 1) do
      throwError "Fresh safe definition did not have the predicted typed conversion"
  logInfo "Two fresh safe aliases acquired their predicted typed conversions after declaration"

end Owe200.ForkSets.Lists.Native
