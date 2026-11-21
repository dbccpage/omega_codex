import ForkQuotientForward
import QuotientIndependence

namespace Owe200.ForkSets.Quotients.Native

open Lean Lean4Lean Owe200.CoreModel.Source Owe200.DeclarationBridge Owe200.CorrectedHost Owe200.TargetEnvironment

private def sameKind : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .ind, .ind | .lift, .lift => true
  | _, _ => false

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
  for h in [quotientH,classH,indH,liftH,soundH] do
    unless header native h do throwError "Quotient header or its native typing differs: {h.name}"
  for (n, expected) in [(``Quot,QuotKind.type),(``Quot.mk,.ctor),(``Quot.lift,.lift),(``Quot.ind,.ind)] do
    let some (.quotInfo info) := native.find? n | throwError "Missing native quotient constant {n}"
    unless sameKind info.kind expected do throwError "Native quotient kind differs for {n}"
  for n in [``propext,``Quot.sound] do
    let some (.axiomInfo ax) := native.find? n | throwError "Missing permitted axiom {n}"
    unless primitive ax do throwError "The axiom signature or policy differs for {n}"
  unless (native.find? ``Classical.choice).isNone && (native.find? ``sorryAx).isNone do
    throwError "The source environment contains a disallowed declaration"
  logInfo "Five quotient headers type at their reified signatures; four native quotient kinds and both permitted axiom declarations matched"
  let env := Environment.ofKernelEnv native
  for (k,l,r,ps) in [(Computation.lift,``liftRedex,``liftBranch,[`u,`v]),(.induction,``indRedex,``indBranch,[`u])] do
    let a ← getConstInfoDefn l
    let b ← getConstInfoDefn r
    let levels i := (ps.map Level.param)[i]?.getD .zero
    unless a.type == b.type && decide (lower ps a.value = some k.rule.lhs) && decide (lower ps b.value = some k.rule.rhs) &&
        decide (lower ps a.type = some k.rule.type) && observes env ps [] a.value b.value a.type &&
        checkedOpen env ps k levels k.binders a.value b.value a.type [] {} [] do
      throwError "The native quotient syntax, typed equality or open weak-head reduct differs for {l}"
    logInfo m!"{l}: closed and open typed conversion, both endpoints, the assigned type and open weak-head reduction matched"
  for k in [false,true] do
    let n := Logic.name k
    let some (.defnInfo d) := native.find? n | throwError "Missing published principle"
    unless decide (lower [] d.value = some (.forallE (.sort .zero) (Logic.instanceBody k))) &&
        observes env [] [] (mkConst n) d.value (mkSort 0) &&
        observes env [] [] (mkApp (mkConst ``Not) (mkConst n))
          (mkForall .anonymous .default (mkConst n) (mkConst ``False)) (mkSort 0) do
      throwError "The named statement or its negation differs"
  logInfo "Both published statements and their object negations retained their typed unfoldings with quotients installed"
  let some lists := step native (sourceDecl% List) | throwError "Standard list declaration failed in the permitted kernel"
  let some (.recInfo recursor) := lists.find? ``List.rec | throwError "Missing generated list recursor"
  let recTerm := mkConst recursor.name (recursor.levelParams.map Level.param)
  unless (native.find? ``List.rec).isNone && observes (.ofKernelEnv lists) recursor.levelParams [] recTerm recTerm recursor.type do
    throwError "Expected the additional native declaration to type its list recursor"
  logInfo "The permitted native List extension types List.rec, which the displayed reference basis cannot type"

end Owe200.ForkSets.Quotients.Native
