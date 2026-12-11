import Aleph.«0.4.4.0.49.ForestAcyclicity»

/-!
# Aleph.«0.4.4.0.50.ForestOracle»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/ForestOracle.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

open WitnessedDifference FiniteHermitianization LocalCalculus LggrForestAcyclicity
instance : Inhabited Q := ⟨0⟩

def require (ok : Bool) (label : String) : IO Unit :=
  if ok then pure () else throw (IO.userError ("forest: "++label))

def natural (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError "forest: natural field")

def integer (s : String) : IO Int :=
  match s.toInt? with
  | some n => pure n
  | none => throw (IO.userError "forest: integer field")

def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "forest: fraction fields")
  let n ← integer ns
  let d ← natural ds
  require (n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  if hd : 0 < (Int.ofNat d) then pure (Q.mk ⟨n,Int.ofNat d,hd⟩)
  else throw (IO.userError "forest: positive denominator")

def row (t : Array String) : IO Bool := do
  let n ← natural t[2]!
  let m ← natural t[3]!
  require (n>0 && t.size==6+5*m+n && (t[4]! =="0" || t[4]! =="1")) "dimensions"
  let expected := t[4]! =="1"
  let mut ends : Array Nat := #[]
  for i in List.range (2*m) do ends := ends.push (← natural t[5+i]!)
  require (ends.all (fun v => v<n)) "endpoints"
  let mut qs : Array Q := #[]
  for i in List.range (2*m+n+1) do qs := qs.push (← fraction t[5+2*m+i]!)
  let mut ws : List DetectorCarrierCollapse.WEdge := []
  for i in List.range m do
    let a ← integer t[6+4*m+n+i]!
    require (qs[i]!*Q.ofInt 30==Q.ofInt a) "integer scaling"
    ws := ws++[⟨ends[2*i]!,ends[2*i+1]!,a⟩]
  let es := DetectorCarrierCollapse.shape ws
  require (acyclicB es==expected) "acyclicity classification"
  let h := fun e => qs[e]!
  let p := fun v => qs[m+v]!
  let z := fun e => qs[m+n+e]!
  let value := qs[2*m+n]!
  require (value==if expected then 0 else 1) "optimum witness"
  let mut upper : Q := 0
  let mut lower : Q := 0
  for e in List.range m do
    require (decide (mag (z e)≤1)) "dual box"
    upper := upper+mag (h e-(p ends[2*e+1]!-p ends[2*e]!))
    lower := lower+z e*h e
  require (upper==value && lower==value) "primal dual agreement"
  for v in List.range n do
    let mut flow : Q := 0
    for e in List.range m do
      let a : Q := (if v==ends[2*e+1]! then 1 else 0)-(if v==ends[2*e]! then 1 else 0)
      flow := flow+z e*a
    require (flow==0) "dual conservation"
  if expected then
    for e in ws do
      require (e.w==potential ws e.tgt-potential ws e.src) "constructed integer potential"
      let pQ := fun v => LggrMinimaxRecovery.scaled (potential ws v) 30
      require (LggrMinimaxRecovery.scaled e.w 30==pQ e.tgt-pQ e.src) "constructed rational potential"
  pure expected

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "forest: expected table")
  let raw ← IO.FS.readFile path
  let rows := ((raw.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size>1 && rows[rows.size-1]! == "") "final newline"
  let mut yes := 0
  let mut no := 0
  for i in List.range (rows.size-1) do
    let t := (rows[i]!.splitOn " ").toArray
    require (t.size≥6 && t[0]! =="G" && t[1]! ==toString i) "row identity"
    if ← row t then yes:=yes+1 else no:=no+1
  IO.println s!"FOREST_GRAPH_VERIFIED {yes} acyclic {no} cyclic"
