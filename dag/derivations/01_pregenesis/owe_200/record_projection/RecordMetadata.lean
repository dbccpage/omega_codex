import NativeProjection

namespace Owe200.PackedTranslation

open Lean Lean4Lean

deriving instance DecidableEq for VLevel
deriving instance DecidableEq for VExpr

/-- Reify the binder, constant and application fragment used by the kernel
    metadata. Binder names and display modes are absent from VExpr. -/
private def reify (us : List Name) : Expr → Option VExpr
  | .bvar i => some (.bvar i)
  | .sort l => return .sort (← VLevel.ofLevel us l)
  | .const n ls => return .const n (← ls.mapM (VLevel.ofLevel us))
  | .app f a => return .app (← reify us f) (← reify us a)
  | .lam _ A t _ => return .lam (← reify us A) (← reify us t)
  | .forallE _ A t _ => return .forallE (← reify us A) (← reify us t)
  | _ => none

run_cmd do
  unless Lean.githash == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" do
    throwError "The record metadata replay requires corrected Lean 4.33.1."
  let env ← getEnv
  let some (.inductInfo recTy) := env.find? ``Owe200.Packed | throwError "missing Packed"
  let some (.ctorInfo mk) := env.find? ``Owe200.Packed.mk | throwError "missing constructor"
  let some (.recInfo recVal) := env.find? ``Owe200.Packed.rec | throwError "missing recursor"
  unless !recTy.isUnsafe && !mk.isUnsafe && !recVal.isUnsafe &&
      recTy.ctors == [mk.name] && recTy.all == [recTy.name] && !recTy.isRec &&
      recTy.numParams == 0 && recTy.numIndices == 0 && mk.numFields == 2 && mk.numParams == 0 &&
      mk.induct == recTy.name && recVal.all == [recTy.name] && !recVal.k &&
      recVal.numParams == 0 && recVal.numIndices == 0 && recVal.numMotives == 1 && recVal.numMinors == 1 do
    throwError "Unexpected structure or recursor metadata"
  for n in [recTy.name, mk.name, recVal.name] do
    let some info := env.find? n | throwError "Missing {n}"
    let some entry := recordEnv.constants n | throwError "Missing target entry for {n}"
    unless info.levelParams.length == entry.uvars && reify info.levelParams info.type == some entry.type do
      throwError "The constant signature differs for {n}"
    logInfo m!"signature {n} agrees"
  let [rule] := recVal.rules | throwError "Expected one constructor computation"
  unless rule.ctor == mk.name && rule.nfields == 2 &&
      reify recVal.levelParams rule.rhs == some packedIotaRule.rhs do
    throwError "The stored constructor computation differs"
  logInfo "stored recursor rule agrees"
  for (n, idx, target) in [(``Owe200.Packed.carrier, 0, carrier (.bvar 0)),
      (``Owe200.Packed.element, 1, element (.bvar 0))] do
    let some (.defnInfo field) := env.find? n | throwError "Missing field {n}"
    let .lam _ domain body _ := field.value | throwError "Unexpected field body"
    unless domain == Native.typeExpr && body == .proj recTy.name idx (.bvar 0) &&
        Native.lower (reify []) body == some target do
      throwError "The primitive projection differs for {n}"
    logInfo m!"primitive projection {idx} agrees"
  let some (.defnInfo first) := env.find? ``Owe200.Packed.carrierRec | throwError "missing carrierRec"
  let some (.defnInfo second) := env.find? ``Owe200.Packed.elementRec | throwError "missing elementRec"
  unless reify [] first.value == some elementMotive do
    throwError "The first recursor expansion differs"
  let secondBody := second.value.replace fun e =>
    if e == .const first.name [] then some first.value else none
  unless reify [] secondBody == some (.lam box (element (.bvar 0))) do
    throwError "The second recursor expansion differs"
  logInfo "both recursor expansions agree"

end Owe200.PackedTranslation
