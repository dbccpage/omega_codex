import GradeTwo.AgentTwo
import Lean.Data.Json.Parser

namespace GradeTwo.JsonReplay

open Woland.NativeModelBridge

/-- Read the standard parser's object order once at the input boundary. -/
def fromJson : Nat → Lean.Json → Option WireJson
  | 0, _ => none
  | k+1, j => match j with
    | .null => some .null
    | .bool b => some (.bool b)
    | .num n => some (.num n)
    | .str s => some (.str s)
    | .arr xs => return .arr (← xs.mapM (fromJson k))
    | .obj xs => return .obj (← xs.toList.mapM fun (key,value) => do
        return (key, ← fromJson k value))

def readPort (s : String) : Option PortWire := do
  let j ← (Lean.Json.parse s).toOption
  decodePort (← fromJson 4 j)

#guard readPort "{\"schema_ref\":\"S\",\"colour_id\":\"C\",\"port_id\":\"p\"}" == some ⟨"p","C","S"⟩
#guard readPort "{\"colour_id\":\"C\",\"port_id\":\"p\"}" == none
#guard readPort "{\"schema_ref\":\"S\",\"colour_id\":\"C\",\"port_id\":\"p\",\"extra\":true}" == none

example : GradeTwo.AgentTwo.EpkLiftCandidate := by
  fail_if_success
    exact {
      hasSourceObstruction := true
      hasNewCarrier := true
      hasReplay := true
      reducesPhi := true
    }
  exact GradeTwo.AgentTwo.fullEpkLiftCandidate

open ObstructionCore PrimitiveRepairBoundary in
example : repairBoundaryDecision ⟨true,true,true,true⟩ = .repaired ∧
    repairBoundaryDecision ⟨false,true,true,true⟩ = .noRule ∧
    repairBoundaryDecision ⟨true,false,true,true⟩ = .budgetUnknown ∧
    repairBoundaryDecision ⟨true,true,false,true⟩ = .refused ∧
    repairBoundaryDecision ⟨true,true,true,false⟩ = .noRule := by decide

end GradeTwo.JsonReplay
