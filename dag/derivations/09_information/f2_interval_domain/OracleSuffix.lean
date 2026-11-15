/-! Appended to IntervalDomain.lean by the Rust check; not a standalone module. -/
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost
set_option warn.classDefReducibility false
instance : Inhabited Q := ⟨0⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul
  Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f2-interval: " ++ label))
def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n,d,hd⟩)
  else throw (IO.userError "f2-interval: positive raw denominator")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "f2-interval: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "f2-interval: numerator")
  let d ← match ds.toNat? with
    | some d => pure d
    | none => throw (IO.userError "f2-interval: denominator")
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

open F2IntervalDomain WitnessedDifference.LocalCalculus
def points : Array (Int × Int) := #[(0,1),(1,4),(1,2),(3,4),(1,1)]
def increments : Array (Int × Int) := #[(-2,1),(-1,2),(-1,8),(-1,16),(1,16),(1,8),(1,2),(2,1)]
def polynomial (x : Q) : Q := x*(1-x)
def capability (x : UnitPoint Q) : Q := x.val*x.val+1
def dq (f : Q → Q) (a h : Q) : Q := (f (a+h)-f a)/h

def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "f2-interval: expected table")
  let text ← IO.FS.readFile p
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size == 41 && rows[40]! == "") "coverage/final newline"
  let mut row := 0
  for i in List.range points.size do
    for j in List.range increments.size do
      let a ← raw points[i]!.1 points[i]!.2
      let h ← raw increments[j]!.1 increments[j]!.2
      let x := a+h
      let safe := decide (0 < a ∧ a < 1 ∧ mag h < meet a (1-a))
      let t ← fields rows[row]! ["I",toString i,toString j] 12
      values t 3 [x,extend unitId x,mag x,extend capability x,extend (score unitId unitId) x,polynomial x,
        dq (extend unitId) a h,dq (fun y => y) a h,dq mag a h,
        dq (extend (score unitId unitId)) a h,dq polynomial a h,if safe then 1 else 0]
      require (h != 0) "puncture"
      if safe then
        require (dq (extend unitId) a h == dq (fun y => y) a h &&
          dq (extend (score unitId unitId)) a h == dq polynomial a h) "interior extension agreement"
      row := row+1
  require (row == 40) "final coverage"
  IO.println "F2 INTERVAL VERIFIED: 40 rows; interior, boundary, outside and both increment signs"
