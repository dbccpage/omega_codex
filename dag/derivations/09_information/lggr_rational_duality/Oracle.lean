import RationalDuality
open LggrRationalDuality WitnessedDifference FiniteHermitianization LocalCalculus
instance : Inhabited Q := ⟨0⟩

def require (ok : Bool) (label : String) : IO Unit :=
  if ok then pure () else throw (IO.userError ("rational-duality: " ++ label))

def natural (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError "rational-duality: natural field")

def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "rational-duality: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "rational-duality: numerator")
  let d ← natural ds
  require (n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  if hd : 0 < (Int.ofNat d) then pure (Q.mk ⟨n,Int.ofNat d,hd⟩)
  else throw (IO.userError "rational-duality: positive denominator")

def main (args : List String) : IO Unit := do
  let path ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "rational-duality: expected table path")
  let text ← IO.FS.readFile path
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size > 1 && rows[rows.size-1]! == "") "final newline"
  for id in List.range (rows.size-1) do
    let t := (rows[id]!.splitOn " ").toArray
    require (t.size ≥ 3 && t[0]! == toString id) "row identity/order"
    let m ← natural t[1]!
    let n ← natural t[2]!
    require (t.size == 3+m*n+3*m+n+6) "row length"
    let mut vals : Array Q := #[]
    for i in List.range (m*n+3*m+n+2) do
      vals := vals.push (← fraction t[3+i]!)
    let D : Fin m → Fin n → Q := fun e j => vals[e.val*n+j.val]!
    let h : Fin m → Q := fun e => vals[m*n+e.val]!
    let weight : Fin m → Q := fun e => vals[m*n+m+e.val]!
    let x : Fin n → Q := fun j => vals[m*n+2*m+j.val]!
    let z : Fin m → Q := fun e => vals[m*n+2*m+n+e.val]!
    let es : List (Fin m) := List.ofFn (fun i => i)
    let vs : List (Fin n) := List.ofFn (fun i => i)
    let lower := dot es z h
    let upper := cost es vs D h weight x
    let valid := es.all (fun e => decide (mag (z e) ≤ weight e)) &&
      vs.all (fun j => decide (sumF es (fun e => z e*D e j) = 0))
    let admissible := m > 0 && n > 0 && es.all (fun e => decide (0 < weight e))
    require (lower == vals[m*n+3*m+n]!) "dual value"
    require (upper == vals[m*n+3*m+n+1]!) "primal value"
    let offset := 3+m*n+3*m+n+2
    for (actual,k) in [valid, valid && decide (0 < lower), valid && decide (lower=upper), admissible].zipIdx do
      require (t[offset+k]! == toString actual) "predicate value"
    require (!valid || decide (lower ≤ upper)) "weak duality"
  IO.println s!"RATIONAL_DUALITY_VERIFIED {rows.size-1}"
