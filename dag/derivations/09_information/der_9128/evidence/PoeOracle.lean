import WitnessedDifference.ProductOfExperts
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost ProductOfExperts
instance : Inhabited Q := ⟨0⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f4-poe: "++label))
def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n,d,hd⟩)
  else throw (IO.userError "f4-poe: positive raw denominator")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "f4-poe: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "f4-poe: numerator")
  let d ← match ds.toNat? with
    | some d => pure d
    | none => throw (IO.userError "f4-poe: denominator")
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


def parseVector (s : String) : IO (List Q) := (s.splitOn ",").mapM fraction

def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "f4-poe: expected table")
  let lines := ((← IO.FS.readFile p).splitOn "\n").toArray
  require (lines.size==21298 && lines[21297]! == "") "coverage/final newline"
  let mut row := 0
  for n in [1:4] do
    for k in [1:4] do
      for ix in [:3^(n*k)] do
        let digits := (List.range (n*k)).map (fun j => ix/(3^j)%3)
        let rows : List (List Q) := (List.range n).map fun i =>
          (List.range k).map fun j => (Q.ofInt (Int.ofNat (ix/(3^(i*k+j))%3)))/2
        let t := (lines[row]!.splitOn " ").toArray
        require (t.size==8) "field count"
        require (t[0]! == "P" && t[1]! == toString n && t[2]! == toString k && t[3]! == toString ix &&
          t[4]! == String.intercalate "" (digits.map toString)) "identity/order/input matrix"
        let ms ← parseVector t[5]!
        let d ← fraction t[6]!
        require (ms == masses rows && d == denominator rows) "exact masses/denominator"
        if 0<d then
          let ps ← parseVector t[7]!
          require (normalize rows == some ps && total ps == (1:Q)) "normalized distribution"
        else
          require (t[7]! == "NONE" && normalize rows == none) "empty support refusal"
        row := row+1
  require (row==21297) "complete census"
  IO.println "F4 POE VERIFIED: 21297 exact matrices; common support, masses, denominator and normalization"
