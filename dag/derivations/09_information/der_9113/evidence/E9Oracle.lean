import WitnessedDifference.LggrITwoRateDashboard
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source
structure Profile where
  length : Nat
  localCount : Nat
  globalCount : Nat
  signed : Int
  egd : Nat
  ngd : Nat
  pgd : Nat
  zdr : Nat
  deriving BEq, Inhabited

def sample (n code : Nat) : List EvalTriple :=
  (List.range n).map fun k =>
    let v := code / 8^k
    ⟨v / 4 % 2 == 1,v / 2 % 2 == 1,v % 2 == 1⟩
def verdicts (ts : List EvalTriple) : List (Bool × Bool × Bool) :=
  ts.map fun t => (t.e1,t.e2,t.eg)
def sourceProfile (ts : List EvalTriple) : Profile :=
  ⟨ts.length,localPassCount ts,globalPassCount ts,deltaSum ts,egdCount ts,
    classCount isNGDTriple ts,classCount isPGDTriple ts,classCount isZDRTriple ts⟩
def omegaProfile (ts : List EvaluatorGluingDefect.EvalTriple) : Profile :=
  ⟨ts.length,EvaluatorGluingDefect.cnt EvaluatorGluingDefect.loc ts,
    EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gpass ts,EvaluatorGluingDefect.sumDelta ts,
    EvaluatorGluingDefect.egd ts,EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd ts,
    EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd ts,EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr ts⟩
def profileText (p : Profile) : String := String.intercalate " "
  [toString p.length,toString p.localCount,toString p.globalCount,toString p.signed,
   toString p.egd,toString p.ngd,toString p.pgd,toString p.zdr]
def mask (a b : Profile) : Nat :=
  let flags := [a.length == b.length,a.localCount == b.localCount,a.globalCount == b.globalCount,
    a.signed == b.signed,a.egd != b.egd,a.ngd != b.ngd,a.pgd != b.pgd,a.zdr != b.zdr]
  (flags.zip (List.range 8)).foldl (fun s (b,i) => if b then s+2^i else s) 0
def require (b : Bool) (label : String) : IO Unit := if b then pure () else throw (IO.userError label)
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh E9 table")
  let text ← IO.FS.readFile file
  let rows := ((text.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 5402) "sample and pair coverage"
  let mut profiles : Array Profile := #[]
  let mut omegaProfiles : Array Profile := #[]
  for n in List.range 3 do
    for code in List.range (8^n) do
      let i := profiles.size
      let ts := sample n code
      let p := sourceProfile ts;let op := omegaProfile (ts.map toOmega)
      let tok := (rows[i]!.splitOn " ").toArray
      require (tok.size == 11 && tok[0]! == "S" && tok[1]! == toString i && tok[2]! == toString code && tok[3]! == toString n) "profile identity/order"
      require (rows[i]! == s!"S {i} {code} {profileText p}") "source profile"
      require (p == op) "Omega profile"
      profiles := profiles.push p;omegaProfiles := omegaProfiles.push op
  require (profiles.size == 73) "profile coverage"
  require (verdicts (sample 2 7) == verdicts LggrITwoRateDashboard.Source.rateMatchedCleanSamples && verdicts (sample 2 14) == verdicts LggrITwoRateDashboard.Source.rateMatchedCancellingSamples) "exact source fixture"
  require (profiles[16]! == sourceProfile LggrITwoRateDashboard.Source.rateMatchedCleanSamples && profiles[23]! == sourceProfile LggrITwoRateDashboard.Source.rateMatchedCancellingSamples) "named fixture profiles"
  require (profileText profiles[16]! == "2 1 1 0 0 0 0 2" && profileText profiles[23]! == "2 1 1 0 2 1 1 0") "exact fixture counts"
  let mut row := 73
  let mut witnesses := 0
  let mut equalDashboards := 0
  for i in List.range 73 do
    for j in List.range 73 do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 4 && tok[0]! == "P" && tok[1]! == toString i && tok[2]! == toString j) "pair identity/order"
      let m := mask profiles[i]! profiles[j]!
      require (tok[3]! == toString m && m == mask omegaProfiles[i]! omegaProfiles[j]!) "eight-conjunct mask"
      if m == 255 then witnesses := witnesses+1
      if m % 16 == 15 then equalDashboards := equalDashboards+1
      row := row+1
  require (row == rows.size && witnesses == 72 && equalDashboards == 729) "pair census"
  require (mask profiles[16]! profiles[23]! == 255 && mask profiles[23]! profiles[16]! == 255) "complete named witness"
  IO.println "E9 VERIFIED: 73 source/Omega profiles and 5329 ordered pairs; 72 complete witnesses, 729 equal dashboards; exact two-list fixture and all eight conjuncts retained"
