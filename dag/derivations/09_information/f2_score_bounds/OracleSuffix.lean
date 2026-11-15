/-! Appended to ScoreBounds.lean; executes its actual Horner and F2 score bound definitions. -/
namespace ScoreBoundsOracle
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost
open WitnessedDifference.DyadicPresentation WitnessedDifference.LocalCalculus
open F2IntervalDomain F2FundamentalCalculus F2DyadicSchedules F2MinimumPolynomial F2ScoreBounds
set_option warn.classDefReducibility false
instance : Inhabited Q := ⟨0⟩
instance : Inhabited (UnitPoint Q) := ⟨leftEnd⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f2-score-bounds: " ++ label))

def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n, d, hd⟩)
  else throw (IO.userError "f2-score-bounds: positive denominator")

def fraction (s : String) : IO Q := do
  let (ns, ds) ← match s.splitOn "/" with
    | [n, d] => pure (n, d)
    | _ => throw (IO.userError "f2-score-bounds: fraction fields")
  let n ← match ns.toInt? with | some n => pure n | none => throw (IO.userError "f2-score-bounds: numerator")
  let d ← match ds.toNat? with | some d => pure d | none => throw (IO.userError "f2-score-bounds: denominator")
  require (d > 0 && n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  raw n (Int.ofNat d)

def values (row : String) (headers : List String) (qs : List Q) : IO Unit := do
  let t := (row.splitOn " ").toArray
  require (t.size == headers.length + qs.length) "field count"
  for i in List.range headers.length do
    require (t[i]! == headers[i]!) "row identity/order"
  for i in List.range qs.length do
    let expected ← fraction t[headers.length + i]!
    require (qs[i]! == expected) "arithmetic values"

def point (x : Q) : IO (UnitPoint Q) :=
  if h : InUnit x then pure ⟨x, h⟩ else throw (IO.userError "f2-score-bounds: interval point")

def pow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3 n

def ternaryCoeffs : Nat → Nat → List Q
  | 0, _ => []
  | len + 1, code =>
    let digit : Int := Int.ofNat (code % 3) - 1
    Q.ofInt digit :: ternaryCoeffs len (code / 3)

def catalogCoeffs (idx : Nat) : IO (List Q) :=
  match idx with
  | 0 => do pure [← raw 1 2]
  | 1 => do pure [← raw 1 4, ← raw 1 2]
  | 2 => pure quadCapCoeffs
  | 3 => pure quadDefCoeffs
  | 4 => pure balancedCapCoeffs
  | 5 => pure balancedDefCoeffs
  | 6 => pure cubicCapCoeffs
  | 7 => pure cubicDefCoeffs
  | _ => throw (IO.userError "f2-score-bounds: unknown catalog polynomial")

def namedScoreCoeffs (sc : Nat) : IO (List Q × List Q) :=
  match sc with
  | 0 => pure (quadCapCoeffs, quadDefCoeffs)
  | 1 => pure (balancedCapCoeffs, balancedDefCoeffs)
  | 2 => pure (cubicCapCoeffs, cubicDefCoeffs)
  | _ => throw (IO.userError "f2-score-bounds: unknown score pair")

def stepPair (sid : Nat) : IO (UnitPoint Q × UnitPoint Q) := do
  let (x, y) ← match sid with
    | 0 => pure ((0 : Q), ← raw 1 2)
    | 1 => pure (← raw 1 4, ← raw 3 4)
    | 2 => pure (← raw 4 5, ← raw 1 5)
    | _ => throw (IO.userError "f2-score-bounds: unknown step pair")
  pure (← point x, ← point y)

def scoreInterval (iv : Nat) : IO (UnitPoint Q × UnitPoint Q) := do
  let (a, b) ← match iv with
    | 0 => pure ((0 : Q), (1 : Q))
    | 1 => pure (← raw 1 5, ← raw 4 5)
    | 2 => pure ((0 : Q), ← raw 1 2)
    | 3 => pure (← raw 1 2, (1 : Q))
    | 4 => pure (← raw 1 2, ← raw 1 2)
    | _ => throw (IO.userError "f2-score-bounds: unknown interval")
  pure (← point a, ← point b)

def checkTable (text : String) : IO Unit := do
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size == 644 && rows[643]! == "") "coverage/final newline"
  let mut row := 0
  let halfStep := rightEnd.val - midpoint.val

  for len in List.range 5 do
    for code in List.range (pow3 len) do
      let cs := ternaryCoeffs len code
      let ub := polyUnitBound cs
      let db := polyDerivUnitBound cs
      let rl := polyRemLip cs
      let vm := hornerCurve cs midpoint
      let sm := hornerSlope cs midpoint
      let rem := remainder (hornerCurve cs) (hornerSlope cs) midpoint rightEnd
      let bnd := halfStep * ((hornerModulus cs).value halfStep)
      values rows[row]! ["H", toString len, toString code] [ub, db, rl, vm, sm, rem, bnd]
      require (mag rem ≤ bnd) "Horner remainder bound"
      if len ≤ 2 then
        require (rl == 0 && rem == 0) "affine/constant exactness"
      row := row + 1

  for ic in List.range 8 do
    let csC ← catalogCoeffs ic
    let C := hornerCurve csC
    let g := hornerSlope csC
    for id in List.range 8 do
      let csD ← catalogCoeffs id
      let D := hornerCurve csD
      let h := hornerSlope csD
      let S := score C D
      let Sp := scoreSlope C D g h
      let glip := polyScoreLip csC csD
      for sid in List.range 3 do
        let (x, y) ← stepPair sid
        let sx := S x
        let sy := S y
        let slx := Sp x
        let srem := remainder S Sp x y
        let dist := mag (y.val - x.val)
        let gbnd := dist * ((hornerScoreModulus csC csD).value dist)
        values rows[row]! ["P", toString ic, toString id, toString sid]
          [sx, sy, slx, srem, glip, gbnd]
        let decomp := remainder C g x y * (1 - D x) - C x * remainder D h x y -
          increment C x y * increment D x y
        require (srem == decomp && mag srem ≤ gbnd) "score remainder decomposition/bound"
        row := row + 1

  for sc in List.range 3 do
    let (csC, csD) ← namedScoreCoeffs sc
    let S := score (hornerCurve csC) (hornerCurve csD)
    let Sp := scoreSlope (hornerCurve csC) (hornerCurve csD) (hornerSlope csC) (hornerSlope csD)
    let ulip := polyScoreUnitDefectLip csC csD
    let glip := polyScoreLip csC csD
    for iv in List.range 5 do
      let (a, b) ← scoreInterval iv
      if hle : a.val ≤ b.val then
        let len := b.val - a.val
        for n in List.range 7 do
          let P := dyadicPartition a b hle n
          let ordQ : Q := Q.ofInt (Int.ofNat (order n))
          let inc := increment S a b
          let dsum := P.sum (linear Sp)
          let rsum := P.sum (remainder S Sp)
          let err := mag (inc - dsum)
          let ubnd := ulip * ((len * len) / ordQ)
          let gbnd := glip * ((len * len) / ordQ)
          values rows[row]! ["S", toString sc, toString iv, toString n]
            [inc, dsum, rsum, err, ubnd, gbnd]
          require (inc == dsum + rsum && err == mag rsum && err ≤ ubnd && ubnd ≤ gbnd)
            "dyadic score Riemann sum/bound"
          row := row + 1
      else
        throw (IO.userError "f2-score-bounds: forward interval expected")

  let pts ← ([0, ← raw 1 4, ← raw 1 2, ← raw 4 5, 1] : List Q).mapM point
  let ptArr := pts.toArray
  for sc in List.range 3 do
    let (csC, csD) ← namedScoreCoeffs sc
    let S := score (hornerCurve csC) (hornerCurve csD)
    let Sp := scoreSlope (hornerCurve csC) (hornerCurve csD) (hornerSlope csC) (hornerSlope csD)
    let ulip := polyScoreUnitDefectLip csC csD
    for ix in List.range 5 do
      for iy in List.range 5 do
        let x := ptArr[ix]!
        let y := ptArr[iy]!
        let dist := mag (y.val - x.val)
        for n in [0, 3, 6] do
          let ordQ : Q := Q.ofInt (Int.ofNat (order n))
          let inc := increment S x y
          let oxy := orientedDyadicSum Sp x y n
          let oyx := orientedDyadicSum Sp y x n
          let err := mag (inc - oxy)
          let ubnd := ulip * ((dist * dist) / ordQ)
          values rows[row]! ["R", toString sc, toString ix, toString iy, toString n]
            [inc, oxy, oyx, err, ubnd]
          require (oyx == -oxy && err ≤ ubnd) "oriented score antisymmetry/bound"
          row := row + 1

  require (row == 643) "final coverage"

def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "f2-score-bounds: expected table")
  checkTable (← IO.FS.readFile p)
  IO.println "F2 SCORE BOUNDS VERIFIED: 643 rows; Horner bounds, score remainders, dyadic sums and oriented reversals"
end ScoreBoundsOracle
def main := ScoreBoundsOracle.main
