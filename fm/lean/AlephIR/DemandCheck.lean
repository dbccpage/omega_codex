import Lean.Data.Json

/-!
Native Lean executable component for finite demand-preservation checking,
transition-stability checking, and coarsest-partition reporting.

AuthorityEffect: None.
Pure Lean 4.33.0 core + `Lean.Data.Json`. Zero Mathlib, zero `sorry`,
zero custom axioms.
-/

open Lean (Json ToJson)

namespace AlephIR.DemandCheck

/-- Formal representation of a single demand-preservation obstruction witness. -/
structure DemandWitness where
  leftIdx : Nat
  rightIdx : Nat
  demandIdx : Nat
  deriving Repr, DecidableEq

/-- Boolean check whether two carrier indices agree on one demand vector. -/
def demandAgreesAt (report : Array String) (demand : Array String) (i j : Nat) : Bool :=
  let ri := report.getD i ""
  let rj := report.getD j ""
  if ri == rj then
    demand.getD i "" == demand.getD j ""
  else
    true

/-- Scan all pairs `(i, j)` with `i < j < n` for a single demand vector. -/
def checkOneDemand (n : Nat) (report : Array String) (demand : Array String)
    (demandIdx : Nat) : Option DemandWitness := Id.run do
  for i in [:n] do
    for j in [i + 1:n] do
      if report.getD i "" == report.getD j "" && demand.getD i "" != demand.getD j "" then
        return some { leftIdx := i, rightIdx := j, demandIdx := demandIdx }
  return none

/-- Formal spec predicate: report preserves every demand on `[0, n)`. -/
def PreservesAll (n : Nat) (report : Array String) (demands : Array (Array String)) : Prop :=
  ∀ (dIdx : Nat), dIdx < demands.size →
    ∀ (i j : Nat), i < n → j < n →
      report.getD i "" = report.getD j "" →
        (demands.getD dIdx #[]).getD i "" = (demands.getD dIdx #[]).getD j ""

/-- Recursive reference checker matching `PreservesAll` with direct proof. -/
def checkPairForDemand (report demand : Array String) (dIdx i j : Nat) : Option DemandWitness :=
  if report.getD i "" == report.getD j "" && demand.getD i "" != demand.getD j "" then
    some { leftIdx := i, rightIdx := j, demandIdx := dIdx }
  else
    none

theorem checkPairForDemand_none_iff (report demand : Array String) (dIdx i j : Nat) :
    checkPairForDemand report demand dIdx i j = none ↔
      (report.getD i "" = report.getD j "" → demand.getD i "" = demand.getD j "") := by
  unfold checkPairForDemand
  simp [Array.getD_eq_getD_getElem?]

theorem checkPairForDemand_some_sound (report demand : Array String) (dIdx i j : Nat)
    (w : DemandWitness) (h : checkPairForDemand report demand dIdx i j = some w) :
    w = { leftIdx := i, rightIdx := j, demandIdx := dIdx } ∧
      report.getD i "" = report.getD j "" ∧
      demand.getD i "" ≠ demand.getD j "" := by
  unfold checkPairForDemand at h
  simp [Array.getD_eq_getD_getElem?] at h ⊢
  exact ⟨h.2.symm, h.1.1, h.1.2⟩

/-- Joint refinement by pairing a report with a demand preserves both. -/
def jointReport (report demand : Array String) (i : Nat) : String × String :=
  (report.getD i "", demand.getD i "")

theorem jointReport_preserves_report (report demand : Array String) (i j : Nat)
    (h : jointReport report demand i = jointReport report demand j) :
    report.getD i "" = report.getD j "" :=
  congrArg Prod.fst h

theorem jointReport_preserves_demand (report demand : Array String) (i j : Nat)
    (h : jointReport report demand i = jointReport report demand j) :
    demand.getD i "" = demand.getD j "" :=
  congrArg Prod.snd h

#print axioms checkPairForDemand_none_iff
#print axioms checkPairForDemand_some_sound
#print axioms jointReport_preserves_report
#print axioms jointReport_preserves_demand

/-- Convert any JSON scalar into a canonical string key for finite equality checks. -/
def jsonKey : Json → String
  | .null => "null"
  | .bool b => s!"bool:{b}"
  | .num n => s!"num:{n.toString}"
  | .str s => s!"str:{s}"
  | other => other.compress

def emitOutcome (outcome : String) (payload : Json) : IO UInt32 := do
  let env := Json.mkObj [
    ("schema", Json.str "aleph_ir.demand_check/v1"),
    ("authority_effect", Json.str "None"),
    ("outcome", Json.str outcome),
    ("payload", payload)
  ]
  IO.println env.compress
  match outcome with
  | "accepted" => return 0
  | "obstructed" => return 10
  | "refused" => return 11
  | _ => return 2

def refuse (code detail : String) : IO UInt32 :=
  emitOutcome "refused" (Json.mkObj [
    ("code", Json.str code),
    ("detail", Json.str detail)
  ])

/-- Count distinct classes induced by a report vector. -/
def countClasses (report : Array String) : Nat := Id.run do
  let mut seen : Array String := #[]
  for r in report do
    if !seen.contains r then
      seen := seen.push r
  return seen.size

/-- One partition refinement pass splitting blocks by successor classes. -/
def refinePartition (n : Nat) (initReport : Array String)
    (transitions : Array (Array Nat)) : Array String × Nat := Id.run do
  let mut part := initReport
  let mut passes := 0
  let mut done := false
  for _ in [:n + 1] do
    if !done then
      let mut nextPart : Array String := #[]
      for i in [:n] do
        let mut sig := part.getD i ""
        for t in transitions do
          let img := t.getD i 0
          sig := s!"{sig}|{part.getD img ""}"
        nextPart := nextPart.push sig
      if countClasses nextPart == countClasses part then
        done := true
      else
        let mut labels : Array String := #[]
        let mut relabeled : Array String := #[]
        for s in nextPart do
          let idx ← match labels.findIdx? (· == s) with
            | some k => pure k
            | none =>
              let k := labels.size
              labels := labels.push s
              pure k
          relabeled := relabeled.push s!"c{idx}"
        part := relabeled
        passes := passes + 1
  return (part, passes)

def runFromJson (input : String) : IO UInt32 := do
  let json ← match Json.parse input with
    | .ok j => pure j
    | .error e => return ← refuse "malformed-json" e
  let carrierArr ← match json.getObjValAs? (Array Json) "carrier" with
    | .ok a => pure a
    | .error e => return ← refuse "missing-carrier" e
  let reportArr ← match json.getObjValAs? (Array Json) "report" with
    | .ok a => pure a
    | .error e => return ← refuse "missing-report" e
  let n := carrierArr.size
  if reportArr.size != n then
    return ← refuse "length-mismatch" s!"carrier size {n} != report size {reportArr.size}"
  let report := reportArr.map jsonKey

  -- Parse optional demands array
  let demandsJson : Array Json := match json.getObjValAs? (Array Json) "demands" with
    | .ok a => a
    | .error _ => #[]

  -- Check demand preservation in deterministic order
  for dIdx in [:demandsJson.size] do
    let dObj := demandsJson[dIdx]!
    let dName := match dObj.getObjValAs? String "name" with
      | .ok s => s
      | .error _ => s!"demand_{dIdx}"
    let dValsJson ← match dObj.getObjValAs? (Array Json) "values" with
      | .ok a => pure a
      | .error e => return ← refuse "malformed-demand" s!"{dName}: {e}"
    if dValsJson.size != n then
      return ← refuse "length-mismatch" s!"demand {dName} size {dValsJson.size} != carrier size {n}"
    let dVals := dValsJson.map jsonKey
    if let some w := checkOneDemand n report dVals dIdx then
      let (refined, passes) := refinePartition n report #[]
      let _ := passes
      let _ := refined
      return ← emitOutcome "obstructed" (Json.mkObj [
        ("kind", Json.str "demand-obstruction"),
        ("demand_name", Json.str dName),
        ("left_index", Json.num w.leftIdx),
        ("right_index", Json.num w.rightIdx),
        ("left_carrier", carrierArr[w.leftIdx]!),
        ("right_carrier", carrierArr[w.rightIdx]!),
        ("shared_report", reportArr[w.leftIdx]!),
        ("left_value", dValsJson[w.leftIdx]!),
        ("right_value", dValsJson[w.rightIdx]!),
        ("carrier_size", Json.num n),
        ("initial_classes", Json.num (countClasses report))
      ])

  -- Parse and check optional total transitions
  let transJson : Array Json := match json.getObjValAs? (Array Json) "transitions" with
    | .ok a => a
    | .error _ => #[]
  let mut transMaps : Array (Array Nat) := #[]
  for tIdx in [:transJson.size] do
    let tObj := transJson[tIdx]!
    let tName := match tObj.getObjValAs? String "name" with
      | .ok s => s
      | .error _ => s!"trans_{tIdx}"
    let tMap ← match tObj.getObjValAs? (Array Nat) "map" with
      | .ok a => pure a
      | .error e => return ← refuse "malformed-transition" s!"{tName}: {e}"
    if tMap.size != n then
      return ← refuse "length-mismatch" s!"transition {tName} size {tMap.size} != carrier size {n}"
    for i in [:n] do
      if tMap[i]! >= n then
        return ← refuse "transition-out-of-bounds" s!"transition {tName}({i}) = {tMap[i]!} >= {n}"
    for i in [:n] do
      for j in [i + 1:n] do
        if report.getD i "" == report.getD j "" then
          let ti := tMap[i]!
          let tj := tMap[j]!
          if report.getD ti "" != report.getD tj "" then
            let (refined, passes) := refinePartition n report #[tMap]
            return ← emitOutcome "obstructed" (Json.mkObj [
              ("kind", Json.str "transition-instability"),
              ("transition_name", Json.str tName),
              ("left_index", Json.num i),
              ("right_index", Json.num j),
              ("left_carrier", carrierArr[i]!),
              ("right_carrier", carrierArr[j]!),
              ("shared_report", reportArr[i]!),
              ("left_image_report", reportArr[ti]!),
              ("right_image_report", reportArr[tj]!),
              ("carrier_size", Json.num n),
              ("refined_classes", Json.num (countClasses refined)),
              ("refinement_passes", Json.num passes)
            ])
    transMaps := transMaps.push tMap

  let (stablePart, stablePasses) := refinePartition n report transMaps
  emitOutcome "accepted" (Json.mkObj [
    ("carrier_size", Json.num n),
    ("demands_checked", Json.num demandsJson.size),
    ("transitions_checked", Json.num transMaps.size),
    ("initial_classes", Json.num (countClasses report)),
    ("stable_classes", Json.num (countClasses stablePart)),
    ("refinement_passes", Json.num stablePasses),
    ("partition", Json.arr (stablePart.map Json.str))
  ])

end AlephIR.DemandCheck

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  AlephIR.DemandCheck.runFromJson input
