import Lean.Data.Json
import Aleph.Core.«1.0.Core»

open Lean
open AlephCore

namespace AlephCheckMain

private def mkObj (fields : List (String × Json)) : Json :=
  Json.mkObj fields

private def getField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

private def getOptField (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

private def getIntList (j : Json) : Except String (List Int) := do
  let arr ← j.getArr?
  arr.toList.mapM (fun x => x.getInt?)

private def getNatList (j : Json) : Except String (List Nat) := do
  let arr ← j.getArr?
  arr.toList.mapM (fun x => x.getNat?)

private def getBoolList (j : Json) : Except String (List Bool) := do
  let arr ← j.getArr?
  arr.toList.mapM (fun x => x.getBool?)

private def refusedToString : Fence.Refused → String
  | .container => "container"
  | .space => "space"
  | .time => "time"
  | .distance => "distance"
  | .dimension => "dimension"
  | .metric => "metric"
  | .object => "object"
  | .name => "name"
  | .number => "number"
  | .set => "set"
  | .typeCarrier => "typeCarrier"
  | .category => "category"
  | .observer => "observer"
  | .witness => "witness"
  | .participant => "participant"
  | .inside => "inside"
  | .outside => "outside"
  | .here => "here"
  | .there => "there"
  | .before => "before"
  | .after => "after"
  | .now => "now"
  | .identity => "identity"
  | .difference => "difference"
  | .relation => "relation"
  | .us => "us"
  | .you => "you"
  | .i => "i"
  | .singleton => "singleton"
  | .totality => "totality"
  | .substance => "substance"
  | .state => "state"
  | .unityOfParts => "unityOfParts"

private def parseEncoding : String → Except String Fence.Encoding
  | "fieldlessCarrier" => .ok .fieldlessCarrier
  | "emptyCarrier" => .ok .emptyCarrier
  | "numeralOne" => .ok .numeralOne
  | "singleton" => .ok .singleton
  | "terminal" => .ok .terminal
  | "totality" => .ok .totality
  | "substance" => .ok .substance
  | "state" => .ok .state
  | "unityOfParts" => .ok .unityOfParts
  | "alephMark" => .ok .alephMark
  | "trivialRelation" => .ok .trivialRelation
  | "directedOnBool" => .ok .directedOnBool
  | other => .error s!"unknown encoding: {other}"

private def handleFence (payload : Json) : Except String Json := do
  let encStr ← (← getField payload "encoding").getStr?
  let enc ← parseEncoding encStr
  let tags := Fence.exposed enc
  let len := tags.length
  pure <| mkObj [
    ("exposed", Json.arr (tags.map (fun r => Json.str (refusedToString r))).toArray),
    ("length", toJson len),
    ("min_exposure", toJson Fence.minExposure),
    ("meets_min", toJson (decide (len >= Fence.minExposure)))
  ]

/-! Finite union-find / locus closure mirroring `Aleph.MinusOne`. -/

private def parsePolarity : String → Except String Bool
  | "hit" => .ok true
  | "miss" => .ok false
  | other => .error s!"unknown polarity: {other}"

private def parseRoleIdx : String → Except String Nat
  | "adm" => .ok 0
  | "dem" => .ok 1
  | other => .error s!"unknown role: {other}"

private def parsePort (j : Json) : Except String (Nat × Nat) := do
  let tok ← (← getField j "tok").getNat?
  let roleStr ← (← getField j "role").getStr?
  let role ← parseRoleIdx roleStr
  pure (tok, role)

private partial def ufFind (parent : Array Nat) (x : Nat) : Nat :=
  let p := parent.getD x x
  if p == x then x else ufFind parent p

private def ufUnion (parent : Array Nat) (a b : Nat) : Array Nat :=
  let ra := ufFind parent a
  let rb := ufFind parent b
  if ra == rb then parent
  else if ra < rb then parent.set! rb ra
  else parent.set! ra rb

private def handleMinusOne (payload : Json) : Except String Json := do
  let vArr ← (← getField payload "verdicts").getArr?
  let verdicts ← vArr.toList.mapM (fun x => do parsePolarity (← x.getStr?))
  let gArr ← (← getField payload "glue").getArr?
  let glue ← gArr.toList.mapM (fun pairJson => do
    let pair ← pairJson.getArr?
    if pair.size != 2 then .error "glue edge must have 2 ports"
    else
      let p ← parsePort (pair.getD 0 Json.null)
      let q ← parsePort (pair.getD 1 Json.null)
      pure (p, q))
  let n := verdicts.length
  for (p, q) in glue do
    if p.1 >= n || q.1 >= n then
      throw s!"port token out of bounds: ({p.1}, {q.1}) for num_toks={n}"
  let totalPorts := 2 * n
  let mut parent : Array Nat := Array.ofFn (fun (i : Fin totalPorts) => i.val)
  for (p, q) in glue do
    parent := ufUnion parent (2 * p.1 + p.2) (2 * q.1 + q.2)
  let roots : Array Nat := Array.ofFn (fun (i : Fin totalPorts) => ufFind parent i.val)
  let uniqueLoci := roots.toList.eraseDups.length
  let unlinked := glue.isEmpty
  let rolePreserving := glue.all (fun (p, q) => p.2 == q.2)
  let mut irreflHit := true
  let vVec := verdicts.toArray
  for t in [0:n] do
    if vVec.getD t false && roots.getD (2 * t) 0 == roots.getD (2 * t + 1) 0 then
      irreflHit := false
  let mut coherent := true
  for t1 in [0:n] do
    for t2 in [t1 + 1:n] do
      if roots.getD (2 * t1) 0 == roots.getD (2 * t2) 0
         && roots.getD (2 * t1 + 1) 0 == roots.getD (2 * t2 + 1) 0
         && vVec.getD t1 false != vVec.getD t2 false then
        coherent := false
  pure <| mkObj [
    ("unlinked", toJson unlinked),
    ("role_preserving", toJson rolePreserving),
    ("irrefl_hit", toJson irreflHit),
    ("coherent", toJson coherent),
    ("num_loci", toJson uniqueLoci)
  ]

private def handleRelationWir (payload : Json) : Except String Json := do
  let relArr ← (← getField payload "rel").getArr?
  let relRows ← relArr.toList.mapM getBoolList
  let n := relRows.length
  for row in relRows do
    if row.length != n then
      throw s!"non-square relation matrix: row len={row.length} != {n}"
  let rel := (relRows.map List.toArray).toArray
  let mut irrefl := true
  let mut symm := true
  for i in [0:n] do
    if (rel.getD i #[]).getD i false then
      irrefl := false
    for j in [0:n] do
      if (rel.getD i #[]).getD j false && !((rel.getD j #[]).getD i false) then
        symm := false
  let leftOpt := getOptField payload "left"
  let rightOpt := getOptField payload "right"
  let (witnessValid, endpointsDistinct) ← match leftOpt, rightOpt with
    | some lj, some rj => do
      let a ← lj.getNat?
      let b ← rj.getNat?
      if a >= n || b >= n then
        throw s!"witness indices ({a}, {b}) out of bounds for n={n}"
      let holds := (rel.getD a #[]).getD b false
      pure (irrefl && holds, a != b)
    | none, none => pure (false, false)
    | _, _ => throw "both left and right must be provided or both omitted"
  pure <| mkObj [
    ("irrefl", toJson irrefl),
    ("symm", toJson symm),
    ("witness_valid", toJson witnessValid),
    ("endpoints_distinct", toJson endpointsDistinct)
  ]

private def firstObstruction (pi need : Array Int) : Option (Nat × Nat) := Id.run do
  let n := pi.size
  for a in [0:n] do
    for b in [0:n] do
      if pi.getD a 0 == pi.getD b 0 && need.getD a 0 != need.getD b 0 then
        return some (a, b)
  return none

private def handleObstruction (payload : Json) : Except String Json := do
  let piList ← getIntList (← getField payload "pi")
  let needList ← getIntList (← getField payload "need")
  if piList.length != needList.length then
    throw s!"length mismatch: pi={piList.length} != need={needList.length}"
  let pi := piList.toArray
  let need := needList.toArray
  let firstOpt := firstObstruction pi need
  let hasObs := firstOpt.isSome
  let certJson : Json := match firstOpt with
    | some (a, b) => mkObj [("a", toJson a), ("b", toJson b)]
    | none => Json.null
  let kp := pi.map (fun a => Json.arr (pi.map (fun b => toJson (a == b))))
  pure <| mkObj [
    ("has_obstruction", toJson hasObs),
    ("first_cert", certJson),
    ("fiber_constant", toJson (!hasObs)),
    ("push_need_apart_irrefl", toJson (!hasObs)),
    ("kernel_pattern", Json.arr kp)
  ]

private def handleFinDecode (payload : Json) : Except String Json := do
  let cList ← getIntList (← getField payload "c")
  let dList ← getBoolList (← getField payload "d")
  let y ← (← getField payload "y").getInt?
  if cList.length != dList.length then
    throw s!"length mismatch: c={cList.length} != d={dList.length}"
  let cArr := cList.toArray
  let dArr := dList.toArray
  let n := cArr.size
  -- Calls the actual Lean kernel definition `AlephCore.Kernel.finDecode`!
  let cFn : Fin n → Int := fun i => cArr.getD i.val 0
  let dFn : Fin n → Bool := fun i => dArr.getD i.val false
  let decoded := Kernel.finDecode cFn dFn y
  pure <| mkObj [("decoded", toJson decoded)]

private def handleRefinementJoint (payload : Json) : Except String Json := do
  let piList ← getIntList (← getField payload "pi")
  let needList ← getIntList (← getField payload "need")
  if piList.length != needList.length then
    throw s!"length mismatch: pi={piList.length} != need={needList.length}"
  let pi := piList.toArray
  let need := needList.toArray
  let n := pi.size
  let jointPairs : Array (Int × Int) := Array.ofFn (fun (i : Fin n) =>
    Kernel.Joint (fun k : Fin n => pi.getD k.val 0) (fun k : Fin n => need.getD k.val 0) i)
  let mut refPi := true
  let mut refNeed := true
  let mut idemp := true
  let mut strictSep := false
  for a in [0:n] do
    for b in [0:n] do
      let ja := jointPairs.getD a (0, 0)
      let jb := jointPairs.getD b (0, 0)
      if ja == jb && pi.getD a 0 != pi.getD b 0 then refPi := false
      if ja == jb && need.getD a 0 != need.getD b 0 then refNeed := false
      let lhs := (ja == jb) && (need.getD a 0 == need.getD b 0)
      let rhs := (ja == jb)
      if lhs != rhs then idemp := false
      if pi.getD a 0 == pi.getD b 0 && need.getD a 0 != need.getD b 0 && ja != jb then
        strictSep := true
  let jointJson := jointPairs.map (fun (p, q) => Json.arr #[toJson p, toJson q])
  pure <| mkObj [
    ("joint_pairs", Json.arr jointJson),
    ("joint_refines_pi", toJson refPi),
    ("joint_refines_need", toJson refNeed),
    ("joint_idempotent", toJson idemp),
    ("strictly_separates_cert", toJson strictSep)
  ]

private def handleAuthCheck (payload : Json) : Except String Json := do
  let repList ← getIntList (← getField payload "report")
  let valList ← getBoolList (← getField payload "valid")
  if repList.length != valList.length then
    throw s!"length mismatch: report={repList.length} != valid={valList.length}"
  let rep := repList.toArray
  let valid := valList.toArray
  let n := rep.size
  let firstSplit : Option (Nat × Nat) := Id.run do
    for a in [0:n] do
      for b in [0:n] do
        if rep.getD a 0 == rep.getD b 0 && valid.getD a false != valid.getD b false then
          return some (a, b)
    return none
  let adequate := firstSplit.isNone
  let factorsOpt ← match getOptField payload "authorize_map" with
    | none => pure Json.null
    | some mapJson => do
      let entries ← mapJson.getArr?
      let pairs ← entries.toList.mapM (fun e => do
        let ea ← e.getArr?
        if ea.size != 2 then throw "authorize_map entry must have 2 ints"
        let k ← (ea.getD 0 Json.null).getInt?
        let v ← (ea.getD 1 Json.null).getInt?
        pure (k, v != 0))
      let okAll := (List.range n).all (fun i =>
        let r := rep.getD i 0
        let v := valid.getD i false
        let authVal := match pairs.find? (fun (k, _) => k == r) with
          | some (_, b) => b
          | none => false
        authVal == v)
      pure (toJson okAll)
  let splitJson := match firstSplit with
    | some (a, b) => Json.arr #[toJson a, toJson b]
    | none => Json.null
  pure <| mkObj [
    ("adequate", toJson adequate),
    ("factors_through_authorizer", factorsOpt),
    ("first_split", splitJson)
  ]

private def parseWordOp : String → Except String Dual.Words.Op
  | "up" => .ok .up
  | "down" => .ok .down
  | other => .error s!"unknown word op: {other}"

private def handleWordsNorm (payload : Json) : Except String Json := do
  let arr ← (← getField payload "ops").getArr?
  let ops ← arr.toList.mapM (fun x => do parseWordOp (← x.getStr?))
  -- Calls the actual Lean kernel definition `AlephCore.Dual.Words.norm`!
  let (up, down) := Dual.Words.norm ops
  pure <| mkObj [("up", toJson up), ("down", toJson down)]

private def arrToC1 (arr : Array Int) : Except String Dual.Cycle.C1 :=
  if arr.size != 3 then .error s!"expected 3-element array, got {arr.size}"
  else .ok fun
    | ⟨0, _⟩ => arr.getD 0 0
    | ⟨1, _⟩ => arr.getD 1 0
    | ⟨2, _⟩ => arr.getD 2 0

private def c1ToJson (c : Dual.Cycle.C1) : Json :=
  Json.arr #[toJson (c ⟨0, by decide⟩), toJson (c ⟨1, by decide⟩), toJson (c ⟨2, by decide⟩)]

private def authorityToStr : AuthorityEffect → String
  | .none => "none"
  | .claimed => "claimed"

private def handleCycleGluing (payload : Json) : Except String Json := do
  let gList ← getIntList (← getField payload "g")
  let g ← arrToC1 gList.toArray
  -- Calls the actual Lean kernel definitions `period`, `certifyGluing`, `d0`, `d0twice`!
  let p := Dual.Cycle.period g
  let rcpt := Dual.Cycle.certifyGluing g
  let (d0Json, d02Json) ← match getOptField payload "f" with
    | none => pure (Json.null, Json.null)
    | some fj => do
      let fList ← getIntList fj
      let f ← arrToC1 fList.toArray
      pure (c1ToJson (Dual.Cycle.d0 f), c1ToJson (Dual.Cycle.d0twice f))
  pure <| mkObj [
    ("period", toJson p),
    ("receipt", mkObj [
      ("local_green", toJson rcpt.localGreen),
      ("global_boundary", toJson rcpt.globalBoundary),
      ("globally_green", toJson rcpt.globallyGreen),
      ("authority", Json.str (authorityToStr rcpt.authority))
    ]),
    ("d0_of_f", d0Json),
    ("d0_twice_of_f", d02Json)
  ]

private def xorParity (vals : List Bool) : Bool :=
  vals.foldl (fun acc v => xor acc v) false

private def removeIdx (vals : List Bool) (idx : Nat) : List Bool :=
  vals.zipIdx.filterMap (fun (v, i) => if i == idx then none else some v)

private def handleFiniteModels (payload : Json) : Except String Json := do
  let (nearJson, sepJson) ← match getOptField payload "left", getOptField payload "right" with
    | some lj, some rj => do
      let l ← lj.getNat?
      let r ← rj.getNat?
      let nearB := (l - r <= 1) && (r - l <= 1)
      pure (toJson nearB, toJson (!nearB))
    | none, none => pure (Json.null, Json.null)
    | _, _ => throw "both left and right must be provided or omitted"
  let memJson ← match getOptField payload "mem_values", getOptField payload "removed_index" with
    | some vj, some ij => do
      let vals ← getBoolList vj
      let idx ← ij.getNat?
      let rem := removeIdx vals idx
      pure <| mkObj [
        ("remaining", Json.arr (rem.map toJson).toArray),
        ("parity", toJson (xorParity vals))
      ]
    | none, none => pure Json.null
    | _, _ => throw "both mem_values and removed_index must be provided or omitted"
  let (availJson, noReadmitJson) ← match getOptField payload "history", getOptField payload "target" with
    | some hj, some tj => do
      let hArr ← hj.getArr?
      let target ← tj.getStr?
      let mut state := false
      let mut withdrawn := false
      for ev in hArr do
        let kind ← (← getField ev "kind").getStr?
        match kind with
        | "admit" =>
          let expr ← (← getField ev "expression").getStr?
          if expr == target then state := true
        | "withdraw" =>
          let expr ← (← getField ev "expression").getStr?
          if expr == target then
            state := false
            withdrawn := true
        | "other" => pure ()
        | other => throw s!"unknown history event kind: {other}"
      pure (toJson state, toJson (state && !withdrawn))
    | none, none => pure (Json.null, Json.null)
    | _, _ => throw "both history and target must be provided or omitted"
  pure <| mkObj [
    ("near_ab", nearJson),
    ("separated_ab", sepJson),
    ("mem_report", memJson),
    ("avail", availJson),
    ("avail_no_readmit", noReadmitJson)
  ]

private def handleLine (line : String) : Json :=
  match Json.parse line with
  | .error e => mkObj [
      ("id", Json.str ""),
      ("op", Json.str ""),
      ("ok", toJson false),
      ("result", mkObj [("error", Json.str s!"invalid request JSON: {e}")]),
      ("authority_effect", Json.str "none")
    ]
  | .ok req =>
    let idStr := (getField req "id" >>= Json.getStr?).toOption.getD ""
    let opStr := (getField req "op" >>= Json.getStr?).toOption.getD ""
    let payload := (getField req "payload").toOption.getD Json.null
    let outcome : Except String Json := match opStr with
      | "fence_exposed" => handleFence payload
      | "minus_one_check" => handleMinusOne payload
      | "relation_wir" => handleRelationWir payload
      | "obstruction_check" => handleObstruction payload
      | "fin_decode" => handleFinDecode payload
      | "refinement_joint" => handleRefinementJoint payload
      | "auth_check" => handleAuthCheck payload
      | "words_norm" => handleWordsNorm payload
      | "cycle_certify_gluing" => handleCycleGluing payload
      | "finite_models_control" => handleFiniteModels payload
      | other => .error s!"unknown op: {other}"
    match outcome with
    | .ok res => mkObj [
        ("id", Json.str idStr),
        ("op", Json.str opStr),
        ("ok", toJson true),
        ("result", res),
        ("authority_effect", Json.str "none")
      ]
    | .error err => mkObj [
        ("id", Json.str idStr),
        ("op", Json.str opStr),
        ("ok", toJson false),
        ("result", mkObj [("error", Json.str err)]),
        ("authority_effect", Json.str "none")
      ]

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      stdout.putStrLn (handleLine trimmed).compress
    loop stdin stdout

end AlephCheckMain

def main (_args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  AlephCheckMain.loop stdin stdout
  stdout.flush
  pure 0
