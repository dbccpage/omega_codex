import Lean
import FromU0ToComputation
open Lean

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

unsafe def inspectModule (env : Environment) (module : Name) : IO Unit := do
  let path ← findOLean module
  let parts ← readModuleDataParts #[path]
  unless parts.size == 1 do throw <| IO.userError "unexpected number of object parts"
  let some (data, _) := parts[0]? | throw <| IO.userError "missing module data"
  unless data.constants.size == data.constNames.size do throw <| IO.userError "name/constant length"
  IO.println <| Json.compress <| Json.mkObj [
    ("module",toJson module.toString),("object",toJson path.toString),
    ("imports",toJson (data.imports.map fun i => i.module.toString)),
    ("extras",toJson (data.extraConstNames.map Name.toString)),
    ("extensions",toJson (data.entries.map fun (k,v) => (k.toString,v.size)))]
  for name in data.constNames, ci in data.constants do
    unless name == ci.name do throw <| IO.userError "constant name mismatch"
    let mut refs := #[]
    for ref in ci.getUsedConstantsAsSet.toList do
      let some idx := env.getModuleIdxFor? ref | throw <| IO.userError s!"missing origin for {ref}"
      refs := refs.push (ref.toString, env.header.moduleNames[idx]!.toString)
    IO.println <| Json.compress <| Json.mkObj [
      ("name",toJson name.toString),("kind",toJson (kind ci)),("unsafe",toJson ci.isUnsafe),
      ("partial",toJson ci.isPartial),("refs",toJson refs)]

#eval Lean.withImportModules #[{module := `FromU0ToComputation}] {} fun env => do
  for m in ["FromU0ToComputation","FromU0ToComputation.AlgebrizationQueryEvasion","FromU0ToComputation.AlgorithmicComplexity","FromU0ToComputation.BoundaryProjectionBridge","FromU0ToComputation.CombinatorAndReversibleBasis","FromU0ToComputation.CyclotomicQFT","FromU0ToComputation.IrreducibilityAndHierarchy","FromU0ToComputation.MultiwayCausalInvariance","FromU0ToComputation.QuantumCircuitBridge"] do inspectModule env m.toName
