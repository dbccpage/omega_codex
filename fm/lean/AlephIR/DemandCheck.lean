import Lean.Data.Json

/-!
Native Lean executable component for finite demand-preservation checking,
transition-stability checking, and stable-partition reporting.

AuthorityEffect: None.
Pure Lean 4.35.0 core + `Lean.Data.Json`. Zero Mathlib, zero `sorry`,
zero custom axioms.

Phase 01 (ALEPHIR_REFACTOR_001) shape:

* The whole input contract is validated by `parseInput` before any checking.
  Missing, non-array or malformed `demands`/`transitions`, duplicate carriers,
  wrong lengths and out-of-range targets are refused (exit 11).  An explicitly
  supplied empty array is a valid empty set.
* Acceptance is decided by `decide`, which is built only from the proved pair
  checker `checkPairForDemand`.  `decide_accepted_iff` states that `decide`
  returns `.accepted` exactly when every demand is preserved (`PreservesAll`)
  and every transition is stable (`StableAll`).  Transition stability is the
  same pair check run on the composed vector `report ∘ t`.
* Partition signatures are structured class identifiers (`List Nat`), not
  strings joined with a delimiter; `canon_eq_iff` states that renumbering
  keeps exactly the distinctions of the signatures.
* Three different authorities, kept apart in the output (`partition_contract`):
  - proved acceptance: `decide_accepted_iff`;
  - checked partition: every reported partition is run through
    `checkPartition`, and `checkPartition_iff` proves that `true` means the
    partition refines the report and is stable under the transitions (an
    adequate partition);
  - unproved minimality: `refinePartition` is meant to be the coarsest such
    partition, but no theorem says so.  The output says `"coarsest":
    "not-proved"`; the Python oracle tests (exhaustive for carriers up to 3)
    are tests, not a proof.
-/

open Lean (Json ToJson)

namespace AlephIR.DemandCheck

/-- Formal representation of a single demand-preservation obstruction witness. -/
structure DemandWitness where
  leftIdx : Nat
  rightIdx : Nat
  demandIdx : Nat
  deriving Repr, DecidableEq

/-- Formal spec predicate: report preserves every demand on `[0, n)`. -/
def PreservesAll (n : Nat) (report : Array String) (demands : Array (Array String)) : Prop :=
  ∀ (dIdx : Nat), dIdx < demands.size →
    ∀ (i j : Nat), i < n → j < n →
      report.getD i "" = report.getD j "" →
        (demands.getD dIdx #[]).getD i "" = (demands.getD dIdx #[]).getD j ""

/-- Pair checker for one demand vector. -/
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

/-- Every ordered index pair on `[0, n)`, row-major. -/
def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

theorem mem_allPairs {n : Nat} {p : Nat × Nat} :
    p ∈ allPairs n ↔ p.1 < n ∧ p.2 < n := by
  rcases p with ⟨i, j⟩
  simp [allPairs]

/-- The executable one-demand scan: the proved pair checker over all pairs. -/
def checkOneDemand (n : Nat) (report demand : Array String) (dIdx : Nat) :
    Option DemandWitness :=
  (allPairs n).findSome? fun p => checkPairForDemand report demand dIdx p.1 p.2

theorem checkOneDemand_none_iff (n : Nat) (report demand : Array String) (dIdx : Nat) :
    checkOneDemand n report demand dIdx = none ↔
      ∀ i j, i < n → j < n →
        report.getD i "" = report.getD j "" → demand.getD i "" = demand.getD j "" := by
  unfold checkOneDemand
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h i j hi hj
    exact (checkPairForDemand_none_iff report demand dIdx i j).1
      (h (i, j) (mem_allPairs.2 ⟨hi, hj⟩))
  · intro h p hp
    exact (checkPairForDemand_none_iff report demand dIdx p.1 p.2).2
      (h p.1 p.2 (mem_allPairs.1 hp).1 (mem_allPairs.1 hp).2)

theorem checkOneDemand_some_sound (n : Nat) (report demand : Array String) (dIdx : Nat)
    (w : DemandWitness) (h : checkOneDemand n report demand dIdx = some w) :
    w.leftIdx < n ∧ w.rightIdx < n ∧ w.demandIdx = dIdx ∧
      report.getD w.leftIdx "" = report.getD w.rightIdx "" ∧
      demand.getD w.leftIdx "" ≠ demand.getD w.rightIdx "" := by
  obtain ⟨p, hp, hw⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨rfl, hr, hd⟩ := checkPairForDemand_some_sound report demand dIdx p.1 p.2 w hw
  exact ⟨(mem_allPairs.1 hp).1, (mem_allPairs.1 hp).2, rfl, hr, hd⟩

/-- Executable all-demands scan in demand order. -/
def checkDemands (n : Nat) (report : Array String) (demands : Array (Array String)) :
    Option DemandWitness :=
  (List.range demands.size).findSome? fun d => checkOneDemand n report (demands.getD d #[]) d

theorem checkDemands_none_iff (n : Nat) (report : Array String)
    (demands : Array (Array String)) :
    checkDemands n report demands = none ↔ PreservesAll n report demands := by
  unfold checkDemands PreservesAll
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h d hd
    exact (checkOneDemand_none_iff n report _ d).1 (h d (List.mem_range.2 hd))
  · intro h d hd
    exact (checkOneDemand_none_iff n report _ d).2 (h d (List.mem_range.1 hd))

/-- Transition stability: report-equal carriers have report-equal images. -/
def StableUnder (n : Nat) (report : Array String) (t : Array Nat) : Prop :=
  ∀ i j, i < n → j < n → report.getD i "" = report.getD j "" →
    report.getD (t.getD i 0) "" = report.getD (t.getD j 0) ""

def StableAll (n : Nat) (report : Array String) (transitions : Array (Array Nat)) : Prop :=
  ∀ tIdx, tIdx < transitions.size → StableUnder n report (transitions.getD tIdx #[])

/-- The report read after one transition step, on `[0, n)`. -/
def composed (n : Nat) (report : Array String) (t : Array Nat) : Array String :=
  ((List.range n).map fun i => report.getD (t.getD i 0) "").toArray

theorem composed_getD (n : Nat) (report : Array String) (t : Array Nat) (i : Nat)
    (hi : i < n) : (composed n report t).getD i "" = report.getD (t.getD i 0) "" := by
  simp [composed, Array.getD_eq_getD_getElem?, hi]

/-- Stability is demand preservation of the composed vector: no new calculus. -/
theorem stableUnder_iff_checkOneDemand (n : Nat) (report : Array String) (t : Array Nat)
    (tIdx : Nat) :
    StableUnder n report t ↔ checkOneDemand n report (composed n report t) tIdx = none := by
  rw [checkOneDemand_none_iff]
  constructor
  · intro h i j hi hj he
    rw [composed_getD n report t i hi, composed_getD n report t j hj]
    exact h i j hi hj he
  · intro h i j hi hj he
    have := h i j hi hj he
    rwa [composed_getD n report t i hi, composed_getD n report t j hj] at this

def checkTransitions (n : Nat) (report : Array String) (transitions : Array (Array Nat)) :
    Option DemandWitness :=
  (List.range transitions.size).findSome? fun k =>
    checkOneDemand n report (composed n report (transitions.getD k #[])) k

theorem checkTransitions_none_iff (n : Nat) (report : Array String)
    (transitions : Array (Array Nat)) :
    checkTransitions n report transitions = none ↔ StableAll n report transitions := by
  unfold checkTransitions StableAll
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h k hk
    exact (stableUnder_iff_checkOneDemand n report _ k).2 (h k (List.mem_range.2 hk))
  · intro h k hk
    exact (stableUnder_iff_checkOneDemand n report _ k).1 (h k (List.mem_range.1 hk))

inductive Verdict where
  | accepted
  | demandObstruction (w : DemandWitness)
  | transitionObstruction (w : DemandWitness)
  deriving Repr, DecidableEq

/-- The executable acceptance decision. -/
def decide (n : Nat) (report : Array String) (demands : Array (Array String))
    (transitions : Array (Array Nat)) : Verdict :=
  match checkDemands n report demands with
  | some w => .demandObstruction w
  | none =>
    match checkTransitions n report transitions with
    | some w => .transitionObstruction w
    | none => .accepted

/-- Acceptance bridge: the executable verdict is `.accepted` exactly when the
formal demand-preservation and stability conditions hold. -/
theorem decide_accepted_iff (n : Nat) (report : Array String)
    (demands : Array (Array String)) (transitions : Array (Array Nat)) :
    decide n report demands transitions = .accepted ↔
      PreservesAll n report demands ∧ StableAll n report transitions := by
  rw [← checkDemands_none_iff, ← checkTransitions_none_iff]
  unfold decide
  cases checkDemands n report demands <;> cases checkTransitions n report transitions <;> simp

/-- First-occurrence renumbering of signatures. -/
def canon [BEq α] (xs : List α) : List Nat := xs.map fun x => xs.idxOf x

theorem canon_length [BEq α] (xs : List α) : (canon xs).length = xs.length := by
  simp [canon]

/-- Renumbering keeps exactly the distinctions of the signatures. -/
theorem canon_eq_iff [BEq α] [LawfulBEq α] (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) :
    (canon xs)[i]'(by simpa [canon_length] using hi) =
        (canon xs)[j]'(by simpa [canon_length] using hj) ↔ xs[i] = xs[j] := by
  simp only [canon, List.getElem_map]
  constructor
  · intro h
    have ki := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (List.getElem_mem hi))
    have kj := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (List.getElem_mem hj))
    simp only [h] at ki
    exact ki.symm.trans kj
  · intro h
    rw [h]

#print axioms checkPairForDemand_none_iff
#print axioms checkPairForDemand_some_sound
#print axioms checkOneDemand_none_iff
#print axioms checkOneDemand_some_sound
#print axioms checkDemands_none_iff
#print axioms stableUnder_iff_checkOneDemand
#print axioms checkTransitions_none_iff
#print axioms decide_accepted_iff
#print axioms canon_eq_iff

/-- Count distinct classes of a signature list. -/
def countClasses [BEq α] (xs : List α) : Nat := (xs.eraseDups).length

/-- Iterated refinement of `report` under every transition, computed on
structured signatures `(own class, class of each image)`.  Refinement only
splits classes, so at most `n` passes change the count.  Intended to be the
coarsest stable refinement; that is NOT proved.  Its output is checked as an
adequate partition by `checkPartition` before it is reported. -/
def refinePartition (n : Nat) (report : Array String)
    (transitions : Array (Array Nat)) : List Nat × Nat := Id.run do
  let mut part : List Nat := canon ((List.range n).map fun i => report.getD i "")
  let mut passes := 0
  for _ in [:n + 1] do
    let sigs : List (List Nat) := (List.range n).map fun i =>
      part.getD i 0 :: (transitions.toList.map fun t => part.getD (t.getD i 0) 0)
    let next := canon sigs
    if countClasses next == countClasses part then
      break
    part := next
    passes := passes + 1
  return (part, passes)

/-- Class labels of a partition, as strings, so the proved pair checker applies. -/
def partitionLabels (part : List Nat) : Array String := (part.map toString).toArray

/-- Formal spec: equal labels imply equal reports on `[0, n)`. -/
def RefinesReport (n : Nat) (labels report : Array String) : Prop :=
  ∀ i j, i < n → j < n → labels.getD i "" = labels.getD j "" →
    report.getD i "" = report.getD j ""

/-- Executable adequacy check of a reported partition, built only from the
proved scans: refinement is demand preservation of `report` by the labels;
stability is `checkTransitions` on the labels. -/
def checkPartition (n : Nat) (labels report : Array String)
    (transitions : Array (Array Nat)) : Bool :=
  (checkOneDemand n labels report 0).isNone && (checkTransitions n labels transitions).isNone

/-- `checkPartition` accepts exactly the adequate partitions: refining the
report and stable under every transition.  Says nothing about minimality. -/
theorem checkPartition_iff (n : Nat) (labels report : Array String)
    (transitions : Array (Array Nat)) :
    checkPartition n labels report transitions = true ↔
      RefinesReport n labels report ∧ StableAll n labels transitions := by
  rw [← checkTransitions_none_iff]
  unfold checkPartition RefinesReport
  rw [← checkOneDemand_none_iff n labels report 0]
  simp [Option.isNone_iff_eq_none]

#print axioms checkPartition_iff

/-- Convert any JSON value into a canonical key for finite equality checks.
Scalars carry a type prefix; compound values use their canonical compression. -/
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

/-- A validated finite instance. -/
structure Input where
  carrier : Array Json
  reportJson : Array Json
  report : Array String
  demandNames : Array String
  demandJson : Array (Array Json)
  demands : Array (Array String)
  transitionNames : Array String
  transitions : Array (Array Nat)

def knownFields : List String := ["carrier", "report", "demands", "transitions"]

/-- Fetch a required array field; absence and wrong type are distinct refusals. -/
def requiredArray (obj : Json) (field : String) : Except (String × String) (Array Json) :=
  match obj.getObjVal? field with
  | .error _ => .error (s!"missing-{field}", s!"required field {field} is absent")
  | .ok (.arr a) => .ok a
  | .ok other => .error (s!"malformed-{field}", s!"{field} must be an array, got {other.compress}")

def requiredName (obj : Json) (kind : String) (idx : Nat) : Except (String × String) String :=
  match obj.getObjVal? "name" with
  | .ok (.str s) => .ok s
  | .ok other => .error (s!"malformed-{kind}", s!"{kind} {idx} name must be a string, got {other.compress}")
  | .error _ => .error (s!"malformed-{kind}", s!"{kind} {idx} has no name")

def rejectDuplicates (kind : String) (keys : Array String) : Except (String × String) Unit := do
  let mut seen : Std.HashSet String := {}
  for k in keys do
    if seen.contains k then
      throw (s!"duplicate-{kind}", s!"duplicate {kind} {k}")
    seen := seen.insert k

/-- Validate the entire input contract before any mathematical checking. -/
def parseInput (input : String) : Except (String × String) Input := do
  let json ← match Json.parse input with
    | .ok j => pure j
    | .error e => throw ("malformed-json", e)
  let fields ← match json with
    | .obj kvs => pure (kvs.toArray.map (·.1))
    | other => throw ("malformed-json", s!"top level must be an object, got {other.compress}")
  for f in fields do
    unless knownFields.contains f do
      throw ("unknown-field", s!"unknown top-level field {f}")
  let carrier ← requiredArray json "carrier"
  let reportJson ← requiredArray json "report"
  let n := carrier.size
  if reportJson.size != n then
    throw ("length-mismatch", s!"carrier size {n} != report size {reportJson.size}")
  rejectDuplicates "carrier" (carrier.map (·.compress))
  let demandsJson ← requiredArray json "demands"
  let transJson ← requiredArray json "transitions"
  let mut demandNames : Array String := #[]
  let mut demandValues : Array (Array Json) := #[]
  for h : dIdx in [:demandsJson.size] do
    let dObj := demandsJson[dIdx]
    unless dObj matches .obj _ do
      throw ("malformed-demand", s!"demand {dIdx} must be an object, got {dObj.compress}")
    let dName ← requiredName dObj "demand" dIdx
    let vals ← match dObj.getObjVal? "values" with
      | .ok (.arr a) => pure a
      | .ok other => throw ("malformed-demand", s!"demand {dName} values must be an array, got {other.compress}")
      | .error _ => throw ("malformed-demand", s!"demand {dName} has no values")
    if vals.size != n then
      throw ("length-mismatch", s!"demand {dName} size {vals.size} != carrier size {n}")
    demandNames := demandNames.push dName
    demandValues := demandValues.push vals
  rejectDuplicates "demand-name" demandNames
  let mut transNames : Array String := #[]
  let mut transMaps : Array (Array Nat) := #[]
  for h : tIdx in [:transJson.size] do
    let tObj := transJson[tIdx]
    unless tObj matches .obj _ do
      throw ("malformed-transition", s!"transition {tIdx} must be an object, got {tObj.compress}")
    let tName ← requiredName tObj "transition" tIdx
    let tMap ← match tObj.getObjValAs? (Array Nat) "map" with
      | .ok a => pure a
      | .error e => throw ("malformed-transition", s!"{tName}: {e}")
    if tMap.size != n then
      throw ("length-mismatch", s!"transition {tName} size {tMap.size} != carrier size {n}")
    for h : i in [:tMap.size] do
      if tMap[i] >= n then
        throw ("transition-out-of-bounds", s!"transition {tName}({i}) = {tMap[i]} >= {n}")
    transNames := transNames.push tName
    transMaps := transMaps.push tMap
  rejectDuplicates "transition-name" transNames
  return {
    carrier, reportJson, report := reportJson.map jsonKey,
    demandNames, demandJson := demandValues, demands := demandValues.map (·.map jsonKey),
    transitionNames := transNames, transitions := transMaps }

def partitionJson (part : List Nat) : Json := Json.arr (part.toArray.map fun (k : Nat) => Lean.toJson k)

/-- The authority record of a reported partition, or `none` when it fails
`checkPartition` (then nothing is reported as a partition). -/
def partitionContract (n : Nat) (report : Array String) (transitions : Array (Array Nat))
    (part : List Nat) : Option Json :=
  if part.length == n && checkPartition n (partitionLabels part) report transitions then
    some (Json.mkObj [
      ("refines_report", Json.bool true),
      ("stable_under_transitions", Json.bool true),
      ("checked_by", Json.str "checkPartition (checkPartition_iff)"),
      ("coarsest", Json.str "not-proved")])
  else
    none

def runFromJson (input : String) : IO UInt32 := do
  let inp ← match parseInput input with
    | .ok v => pure v
    | .error (code, detail) =>
      return ← emitOutcome "refused" (Json.mkObj [
        ("code", Json.str code), ("detail", Json.str detail)])
  let n := inp.carrier.size
  let initial := countClasses inp.report.toList
  match decide n inp.report inp.demands inp.transitions with
  | .demandObstruction w =>
    let vals := inp.demandJson.getD w.demandIdx #[]
    emitOutcome "obstructed" (Json.mkObj [
      ("kind", Json.str "demand-obstruction"),
      ("demand_name", Json.str (inp.demandNames.getD w.demandIdx "")),
      ("left_index", Json.num w.leftIdx),
      ("right_index", Json.num w.rightIdx),
      ("left_carrier", inp.carrier.getD w.leftIdx .null),
      ("right_carrier", inp.carrier.getD w.rightIdx .null),
      ("shared_report", inp.reportJson.getD w.leftIdx .null),
      ("left_value", vals.getD w.leftIdx .null),
      ("right_value", vals.getD w.rightIdx .null),
      ("carrier_size", Json.num n),
      ("initial_classes", Json.num initial)
    ])
  | .transitionObstruction w =>
    let t := inp.transitions.getD w.demandIdx #[]
    let ti := t.getD w.leftIdx 0
    let tj := t.getD w.rightIdx 0
    let (refined, passes) := refinePartition n inp.report #[t]
    let some contract := partitionContract n inp.report #[t] refined
      | emitOutcome "internal-error" (Json.mkObj [
          ("reason", Json.str "refined partition failed checkPartition")])
    emitOutcome "obstructed" (Json.mkObj [
      ("kind", Json.str "transition-instability"),
      ("transition_name", Json.str (inp.transitionNames.getD w.demandIdx "")),
      ("left_index", Json.num w.leftIdx),
      ("right_index", Json.num w.rightIdx),
      ("left_carrier", inp.carrier.getD w.leftIdx .null),
      ("right_carrier", inp.carrier.getD w.rightIdx .null),
      ("shared_report", inp.reportJson.getD w.leftIdx .null),
      ("left_image_report", inp.reportJson.getD ti .null),
      ("right_image_report", inp.reportJson.getD tj .null),
      ("carrier_size", Json.num n),
      ("refined_classes", Json.num (countClasses refined)),
      ("refinement_passes", Json.num passes),
      ("refined_partition", partitionJson refined),
      ("partition_contract", contract)
    ])
  | .accepted =>
    let (stablePart, stablePasses) := refinePartition n inp.report inp.transitions
    let some contract := partitionContract n inp.report inp.transitions stablePart
      | emitOutcome "internal-error" (Json.mkObj [
          ("reason", Json.str "stable partition failed checkPartition")])
    emitOutcome "accepted" (Json.mkObj [
      ("carrier_size", Json.num n),
      ("demands_checked", Json.num inp.demands.size),
      ("transitions_checked", Json.num inp.transitions.size),
      ("initial_classes", Json.num initial),
      ("stable_classes", Json.num (countClasses stablePart)),
      ("refinement_passes", Json.num stablePasses),
      ("partition", partitionJson stablePart),
      ("partition_contract", contract)
    ])

end AlephIR.DemandCheck

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  AlephIR.DemandCheck.runFromJson input
