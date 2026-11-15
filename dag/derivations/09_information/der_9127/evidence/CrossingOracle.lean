import WitnessedDifference.SingleCrossing
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost
set_option warn.classDefReducibility false
instance : Inhabited Q := ⟨0⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul
  Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f3-crossing: " ++ label))
def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n,d,hd⟩)
  else throw (IO.userError "f3-crossing: positive raw denominator")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "f3-crossing: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "f3-crossing: numerator")
  let d ← match ds.toNat? with
    | some d => pure d
    | none => throw (IO.userError "f3-crossing: denominator")
  require (d > 0 && n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  raw n (Int.ofNat d)
def fields (row : String) (headers : List String) (extra : Nat) : IO (Array String) := do
  let t := (row.splitOn " ").toArray
  require (t.size == headers.length+extra) "field count"
  for i in List.range headers.length do
    require (t[i]! == headers[i]!) "row identity/order"
  pure t
def values (t : Array String) (start : Nat) (qs : List Q) : IO Unit := do
  for i in List.range qs.length do
    let expected ← fraction t[start+i]!
    require (qs[i]! == expected) "arithmetic values"


open WitnessedDifference.LocalCalculus WitnessedDifference.ActivationScore
open WitnessedDifference.SingleCrossing

def multipleSlope (x : Q) : Q := (x-mid/2)*(x-mid)*(x-(1-mid/2))

def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "f3-crossing: expected table")
  let text ← IO.FS.readFile p
  let rows := (text.splitOn "\n").toArray
  require (rows.size == 607 && rows[606]! == "") "coverage/final newline"
  let mut row := 0
  for i in List.range 33 do
    let x ← raw (Int.ofNat i) 32
    let t ← fields rows[row]! ["P",toString i] 7
    values t 2 [x,peak x,peakSlope x,endpointSpike x,bowl x,2*(x-mid),multipleSlope x]
    if i < 16 then require (0 < peakSlope x && peak x < peak mid) "left strict side"
    if 16 < i then require (peakSlope x < 0 && peak x < peak mid) "right strict side"
    if i == 16 then require (peakSlope x == 0 && peak x == peak mid) "crossing"
    row := row+1
  for i in List.range 33 do
    for j in List.range 33 do
      if i < j then
        let x ← raw (Int.ofNat i) 32
        let y ← raw (Int.ofNat j) 32
        let c := x+half (y-x)
        let t ← fields rows[row]! ["M",toString i,toString j] 7
        values t 3 [x,y,c,peak y-peak x,peakSlope c,peakSlope c*(y-x),endpointSpike y-endpointSpike x]
        require (x < c && c < y && peak y-peak x == peakSlope c*(y-x)) "mean-value witness"
        if j <= 16 then require (peak x < peak y) "increasing"
        if 16 <= i then require (peak y < peak x) "decreasing"
        row := row+1
  for i in List.range 5 do
    for j in List.range 9 do
      let star := Int.ofNat i-2
      let a := Int.ofNat j-4
      let t ← fields rows[row]! ["I",toString i,toString j] 3
      values t 3 [Q.ofInt (star-a),Q.ofInt (SourceInteger.alwaysPositiveDerivative a),
        Q.ofInt (if a < star then 1 else if star < a then -1 else 0)]
      require (!(a < star) || 0 < star-a) "integer before"
      require (!(star < a) || star-a < 0) "integer after"
      row := row+1
  require (endpointSpike mid < endpointSpike 1) "endpoint counterexample"
  require (row == 606) "final coverage"
  IO.println "F3 VERIFIED: 33 points; 528 mean-value pairs; 45 integer sign probes"
