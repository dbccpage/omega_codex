import WitnessedDifference.LggrIDefectMoments
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source
structure Moment where
  n : Nat
  e : Nat
  d : Int
  ng : Nat
  pg : Nat
  zd : Nat

def sample (n code : Nat) : List EvalTriple :=
  (List.range n).map fun k =>
    let v := code / 8^k
    ⟨v / 4 % 2 == 1,v / 2 % 2 == 1,v % 2 == 1⟩
def bit (b : Bool) : Nat := if b then 1 else 0
def require (b : Bool) (label : String) : IO Unit := if b then pure () else throw (IO.userError label)
def natField (s : String) : IO Nat := match s.toNat? with
  | some n => pure n | none => throw (IO.userError "invalid natural count")
def intField (s : String) : IO Int := match s.toInt? with
  | some n => pure n | none => throw (IO.userError "invalid signed count")
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh E6 table")
  let text ← IO.FS.readFile file
  let rows := ((text.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 37449) "sample coverage"
  let mut row := 0
  let mut signedGroups : Array Moment := #[]
  let mut fullGroups : Array Moment := #[]
  for n in List.range 6 do
    for code in List.range (8^n) do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 9 && tok[0]! == toString n && tok[1]! == toString code) "sample identity/order"
      let e ← natField tok[2]!;let ng ← natField tok[4]!;let pg ← natField tok[5]!;let zd ← natField tok[6]!
      let d ← intField tok[7]!
      require (e ≤ n) "EGD length bound"
      require (-(e : Int) ≤ d && d ≤ (e : Int)) "signed bounds"
      require (((e : Int)+d)%2 == 0 && ((e : Int)-d)%2 == 0) "even moment"
      require ((e : Int)+d == 2*(pg : Int)) "plus moment"
      require ((e : Int)-d == 2*(ng : Int)) "minus moment"
      require (((e : Int)+d)/2 == (pg : Int) && ((e : Int)-d)/2 == (ng : Int)) "exact half recovery"
      require (e+zd == n && n-e == zd) "partition complement"
      let ts := sample n code;let os := ts.map toOmega
      require (egdCount ts == e && EvaluatorGluingDefect.egd os == e) "source/Omega EGD"
      require (deltaSum ts == d && EvaluatorGluingDefect.sumDelta os == d) "source/Omega signed sum"
      require (classCount isNGDTriple ts == ng && EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd os == ng && classCount isPGDTriple ts == pg && EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd os == pg && classCount isZDRTriple ts == zd && EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr os == zd) "source/Omega class counts"
      require (tok[3]! == toString (bit (ts.all isZDRTriple)) && ts.all isZDRTriple == os.all EvaluatorGluingDefect.zdr) "source all ZDR"
      let flags := ts.map isEGDTriple
      let flagText := if ts.isEmpty then "EMPTY" else String.intercalate "," (flags.map fun b => toString (bit b))
      require (tok[8]! == flagText && flags == os.map EvaluatorGluingDefect.nz) "occurrence flags"
      let current : Moment := ⟨n,e,d,ng,pg,zd⟩
      if let some old := signedGroups.find? (fun q => q.e == e && q.d == d) then
        require (old.ng == ng && old.pg == pg) "two-moment uniqueness"
      else signedGroups := signedGroups.push current
      if let some old := fullGroups.find? (fun q => q.n == n && q.e == e && q.d == d) then
        require (old.ng == ng && old.pg == pg && old.zd == zd) "full partition uniqueness"
      else fullGroups := fullGroups.push current
      row := row+1
  require (row == rows.size && signedGroups.size == 21 && fullGroups.size == 56) "moment class coverage"
  IO.println "E10 VERIFIED: 37449 source/Omega moment reconstructions; exact half recovery, bounds, parity and occurrence partition; 21 signed and 56 full moment classes"
