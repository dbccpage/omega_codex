import WitnessedDifference.ActivationScore
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost
set_option warn.classDefReducibility false
instance : Inhabited Q := ⟨0⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul
  Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f2-calculus: " ++ label))
def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n,d,hd⟩)
  else throw (IO.userError "f2-calculus: positive raw denominator")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "f2-calculus: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "f2-calculus: numerator")
  let d ← match ds.toNat? with
    | some d => pure d
    | none => throw (IO.userError "f2-calculus: denominator")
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
def points : Array (Int × Int) := #[(-1,1),(0,1),(1,4),(1,2),(1,1),(2,1)]
def increments : Array (Int × Int) := #[(-1,2),(1,2),(-1,4),(1,4),(-1,8),(1,8),(-1,16),(1,16)]
def cap (x : Q) : Q := x*x+1
def cubic (x : Q) : Q := score cap (fun x => x) x
def dq (f : Q → Q) (a h : Q) : Q := (f (a+h)-f a)/h

def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "f2-calculus: expected table")
  let text ← IO.FS.readFile p
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size == 49 && rows[48]! == "") "coverage/final newline"
  let mut row := 0
  for i in List.range points.size do
    for j in List.range increments.size do
      let a ← raw points[i]!.1 points[i]!.2
      let h ← raw increments[j]!.1 increments[j]!.2
      let t ← fields rows[row]! ["F2",toString i,toString j] 9
      values t 3 [peak a,cubic a,dq cubic a h,slope cap (fun x => x) a (a+a) 1,
        dq peak a h,1-a-a,dq bowl mid h,dq cusp mid h,mag (dq peak a h-(1-a-a))]
      require (h != 0 && mag (dq peak a h-(1-a-a)) == mag h) "punctured quadratic error"
      row := row+1
  require (row == 48) "final coverage"
  IO.println "F2 VERIFIED: 48 rows; positive and negative nonzero increments"
