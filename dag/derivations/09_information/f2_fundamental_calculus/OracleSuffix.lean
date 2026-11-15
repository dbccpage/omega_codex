/-! Appended to FundamentalCalculus.lean; runs its actual finite definitions. -/
namespace FTCOracle
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost
open F2IntervalDomain F2FundamentalCalculus WitnessedDifference.LocalCalculus
set_option warn.classDefReducibility false
instance : Inhabited Q := ⟨0⟩
instance : Inhabited (UnitPoint Q) := ⟨leftEnd⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f2-ftc: " ++ label))
def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n,d,hd⟩)
  else throw (IO.userError "f2-ftc: positive denominator")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "f2-ftc: fraction fields")
  let n ← match ns.toInt? with | some n => pure n | none => throw (IO.userError "f2-ftc: numerator")
  let d ← match ds.toNat? with | some d => pure d | none => throw (IO.userError "f2-ftc: denominator")
  require (d > 0 && n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  raw n (Int.ofNat d)
def values (row : String) (headers : List String) (qs : List Q) : IO Unit := do
  let t := (row.splitOn " ").toArray
  require (t.size == headers.length+qs.length) "field count"
  for i in List.range headers.length do
    require (t[i]! == headers[i]!) "row identity/order"
  for i in List.range qs.length do
    let expected ← fraction t[headers.length+i]!
    require (qs[i]! == expected) "arithmetic values"

def point (x : Q) : IO (UnitPoint Q) :=
  if h : InUnit x then pure ⟨x,h⟩ else throw (IO.userError "f2-ftc: interval point")
def pathFrom (a : UnitPoint Q) : (xs : List (UnitPoint Q)) → IO (Σ b : UnitPoint Q, Partition a b)
  | [] => pure ⟨a,.nil a⟩
  | x::xs => do
    if h : a.val < x.val then
      let ⟨b,p⟩ ← pathFrom x xs
      pure ⟨b,.cons h p⟩
    else throw (IO.userError "f2-ftc: strictly increasing partition")
structure Path where
  a : UnitPoint Q
  b : UnitPoint Q
  value : Partition a b
def path (xs : List Q) : IO Path := do
  let ps ← xs.mapM point
  match ps with
  | [] => throw (IO.userError "f2-ftc: nonempty point list")
  | a::tail =>
    let ⟨b,p⟩ ← pathFrom a tail
    pure ⟨a,b,p⟩
def cuts (id : Nat) : IO (List Q) := do
  if id < 64 then
    let mut xs : List Q := [0]
    for j in List.range 6 do
      if (id / (2^j)) % 2 == 1 then xs := xs ++ [← raw (Int.ofNat (j+1)) 7]
    pure (xs ++ [1])
  else match id with
  | 64 => pure [0,← raw 1 7,← raw 2 5,← raw 9 10,1]
  | 65 => pure [0,← raw 1 16,← raw 1 2,← raw 15 16,1]
  | 66 => pure [← raw 1 5,← raw 2 5,← raw 4 5]
  | 67 => pure [← raw 1 2]
  | _ => throw (IO.userError "f2-ftc: unknown partition")
def curve (k : Nat) : UnitPoint Q → Q :=
  match k with
  | 0 => fun x => 3*x.val+2
  | 1 => squareCurve
  | 2 => peakCurve
  | 3 => bowlCurve WitnessedDifference.ActivationScore.mid
  | _ => jumpPrimitive
def slope (k : Nat) : UnitPoint Q → Q :=
  match k with
  | 0 => fun _ => 3
  | 1 => squareSlope
  | 2 => peakSlope
  | 3 => bowlSlope WitnessedDifference.ActivationScore.mid
  | _ => jumpDensity
def insertCut (x : Q) : List Q → List Q
  | [] => [x]
  | y::ys => if x == y then y::ys else if x < y then x::y::ys else y::insertCut x ys

def checkTable (text : String) : IO Unit := do
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size == 788 && rows[787]! == "") "coverage/final newline"
  let mut row := 0
  for p in List.range 68 do
    let P ← path (← cuts p)
    let m := P.value.mesh
    let length := P.b.val-P.a.val
    let squares := P.value.sum (fun x y => (y.val-x.val)*(y.val-x.val))
    for k in List.range 5 do
      let F := curve k
      let g := slope k
      let endpoint := increment F P.a P.b
      let s := P.value.sum (linear g)
      let r := P.value.sum (remainder F g)
      let t := P.value.sum (increment F)
      let bound := if k == 0 then 0 else if k == 4 then 2*length else length*m
      values rows[row]! ["P",toString p,toString k]
        [endpoint,s,r,t,m,squares,bound,increment F P.b P.a]
      require (endpoint == s+r && endpoint == t && mag r ≤ bound) "finite telescope/error"
      row := row+1
  let points := #[leftEnd,quarter,midpoint,threeQuarters,rightEnd]
  for k in List.range 5 do
    for i in List.range 5 do
      for j in List.range 5 do
        let x := points[i]!
        let y := points[j]!
        values rows[row]! ["E",toString k,toString i,toString j]
          [increment (curve k) x y,linear (slope k) x y,remainder (curve k) (slope k) x y]
        row := row+1
  for k in List.range 5 do
    for i in List.range 5 do
      for j in List.range 5 do
        for l in List.range 5 do
          if i < j && j < l then
            let x := points[i]!
            let y := points[j]!
            let z := points[l]!
            let d := defect (linear (slope k)) x y z
            let rhs := (slope k y-slope k x)*(z.val-y.val)
            let rd := defect (remainder (curve k) (slope k)) x y z
            values rows[row]! ["C",toString k,toString i,toString j,toString l]
              [d,rhs,rd,defect (increment (curve k)) x y z]
            require (d == rhs && rd == -d) "defect identity"
            row := row+1
  let pairs := (List.range 64).map (fun p => (p,(17*p+3)%64)) ++ [(0,64),(1,65),(64,65),(65,64)]
  for (p,q) in pairs do
    let xs ← cuts p
    let ys ← cuts q
    let union := ys.foldl (fun us x => insertCut x us) xs
    for x in xs ++ ys do require (union.any (fun y => x == y)) "retained cut"
    let P ← path xs
    let T ← path ys
    let U ← path union
    require (P.a.val == T.a.val && P.b.val == T.b.val &&
      U.a.val == P.a.val && U.b.val == P.b.val) "same endpoints"
    for k in List.range 4 do
      let s := P.value.sum (linear (slope k))
      let t := T.value.sum (linear (slope k))
      let u := U.value.sum (linear (slope k))
      let bp := if k == 0 then 0 else 2*P.value.mesh
      let bq := if k == 0 then 0 else 2*T.value.mesh
      values rows[row]! ["R",toString p,toString q,toString k]
        [s,t,u,mag (s-t),mag (u-s),mag (u-t),bp+bq]
      require (mag (u-s) ≤ bp && mag (u-t) ≤ bq && mag (s-t) ≤ bp+bq) "refinement bounds"
      row := row+1
  require (row == 787) "final coverage"

def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "f2-ftc: expected table")
  checkTable (← IO.FS.readFile p)
  IO.println "F2 FTC VERIFIED: 787 rows; 68 partitions, signed remainders, defects and common refinements"
end FTCOracle
def main := FTCOracle.main
