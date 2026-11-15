import RationalCycle
import RationalForest
import CochainRecovery
open WitnessedDifference FiniteHermitianization LocalCalculus LggrRationalDuality
instance : Inhabited Q := ⟨0⟩

def require (ok : Bool) (label : String) : IO Unit :=
  if ok then pure () else throw (IO.userError ("cochain: " ++ label))

def natural (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError "cochain: natural field")

def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "cochain: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "cochain: numerator")
  let d ← natural ds
  require (n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  if hd : 0 < (Int.ofNat d) then pure (Q.mk ⟨n,Int.ofNat d,hd⟩)
  else throw (IO.userError "cochain: positive denominator")

private def cycle (t : Array String) : IO Unit := do
  let n ← natural t[2]!
  let j ← natural t[3]!
  require (n>0 && j<n && t.size==5+5*n+4) "cycle dimensions"
  let bits := t[4]!.toList.toArray
  require (bits.size==n && bits.all (fun c => c=='0' || c=='1')) "orientation"
  let mut vals : Array Q := #[]
  for i in List.range (5*n+4) do vals := vals.push (← fraction t[5+i]!)
  let w := fun e => vals[e]!
  let h := fun e => vals[n+e]!
  let u := fun e => vals[2*n+e]!
  let z := fun e => vals[3*n+e]!
  let alt := fun e => vals[4*n+e]!
  let forward := fun e => bits[e]! =='1'
  let es := List.range n
  require (es.all (fun e => decide (0<w e ∧ w j≤w e))) "minimum weight"
  let hol := LggrRationalCycle.hol n (LggrRationalCycle.along forward h)
  let phi := w j*mag hol
  let primal := LggrRationalCycle.orientedCost n forward w h u
  let other := LggrRationalCycle.orientedCost n forward w h alt
  require (hol==vals[5*n]! && phi==vals[5*n+1]! && primal==phi) "cycle optimum"
  require (other==vals[5*n+2]! && decide (phi≤other)) "alternative potential"
  let sourceDefect := if forward (n-1) then hol else -hol
  require (sourceDefect==vals[5*n+3]!) "source circulation orientation"
  let D := fun e v =>
    let src := if forward e then e else (e+1)%n
    let dst := if forward e then (e+1)%n else e
    (if v==dst then (1:Q) else 0)-(if v==src then (1:Q) else 0)
  require (es.all (fun e => decide (mag (z e)≤w e))) "dual box"
  require (es.all (fun v => sumF es (fun e => z e*D e v)==0)) "dual circulation"
  require (sumF es (fun e => z e*h e)==phi) "dual pairing"

private def forest (t : Array String) : IO Unit := do
  let n ← natural t[2]!
  let m ← natural t[3]!
  require (n>0 && t.size==4+4*m+n) "forest dimensions"
  let mut ends : Array Nat := #[]
  for i in List.range (2*m) do ends := ends.push (← natural t[4+i]!)
  require (ends.all (fun v => v<n)) "forest endpoints"
  let mut vals : Array Q := #[]
  for i in List.range (m+n) do vals := vals.push (← fraction t[4+2*m+i]!)
  let mut order : Array Nat := #[]
  for i in List.range m do order := order.push (← natural t[4+3*m+n+i]!)
  require (order.all (fun e => e<m) && (List.range m).all (fun e => order.toList.count e==1)) "forest permutation"
  let edge := fun i => (ends[2*i]!,ends[2*i+1]!)
  let shape := order.toList.map edge
  require (LggrRationalForest.peelB shape) "forest peeling"
  for i in List.range m do
    require (vals[i]! ==vals[m+ends[2*i+1]!]!-vals[m+ends[2*i]!]!) "forest exactness"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "cochain: expected table")
  let raw ← IO.FS.readFile path
  let rows := ((raw.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size>1 && rows[rows.size-1]! == "") "final newline"
  let mut cycles := 0
  let mut forests := 0
  for id in List.range (rows.size-1) do
    let t := (rows[id]!.splitOn " ").toArray
    require (t.size≥4 && t[1]! ==toString id) "row identity"
    if t[0]! == "C" then cycle t; cycles := cycles+1
    else if t[0]! == "F" then forest t; forests := forests+1
    else require false "row kind"
  IO.println s!"COCHAIN_VERIFIED {cycles} cycles {forests} forests"

