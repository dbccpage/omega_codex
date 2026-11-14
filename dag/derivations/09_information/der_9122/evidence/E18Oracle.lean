import WitnessedDifference.LggrIGlobalFailure
import WitnessedDifference.LggrIZeroGate
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source LggrIGlobalFailure.Source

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
def rowsOf (p : String) : IO (Array String) := do
  let text ← IO.FS.readFile p
  pure (((text.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray)
def main (args : List String) : IO Unit := do
  let (pa,pb) ← match args with | [a,b] => pure (a,b) | _ => throw (IO.userError "expected fresh E6 and E2 tables")
  let rows ← rowsOf pa;let gaps ← rowsOf pb
  require (rows.size == 37449 && gaps.size == 37449) "sample coverage"
  let mut row := 0
  for n in List.range 6 do
    for code in List.range (8^n) do
      let tok := (rows[row]!.splitOn " ").toArray
      let gt := (gaps[row]!.splitOn " ").toArray
      require (tok.size == 9 && tok[0]! == toString n && tok[1]! == toString code) "sample identity/order"
      require (gt.size == 7 && gt[0]! == tok[0]! && gt[1]! == tok[1]!) "cross-table identity/order"
      let ng ← natField tok[4]!;let localCount ← natField gt[2]!
      let globalCount ← natField gt[3]!
      require (globalCount ≤ n) "global length bound"
      let failure := n-globalCount
      require (ng ≤ failure) "NGD failure bound"
      let lr := failure-ng
      let ts := sample n code;let os := ts.map toOmega
      require (failure == globalFailureCount ts && failure == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gfail os) "source global failure count"
      require (lr == lrgrCount ts && lr == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.lrgr os && failure == ng+lr) "source failure decomposition"
      require ((ng < failure) == (ts.any isLRGRTriple) && (ts.any isLRGRTriple) == (os.any EvaluatorGluingDefect.lrgr)) "strict gap witness"
      require ((ng > 0 && lr > 0) == (ts.any isNGDTriple && ts.any isLRGRTriple)) "both witness guard"
      if n == 0 then require (failure == 0 && ng == 0 && lr == 0) "empty count theorem"
      require (ng == classCount isNGDTriple ts && ng == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd os) "source NGD count"
      require (localCount == localPassCount ts && localCount == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.loc os) "source local count"
      require (gt[3]! == toString (globalPassCount ts) && globalPassCount ts == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gpass os) "source global count"
      require (tok[5]! == toString (classCount isPGDTriple ts) && tok[6]! == toString (classCount isZDRTriple ts) && classCount isPGDTriple ts == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd os && classCount isZDRTriple ts == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr os) "source class counts"
      require (tok[2]! == toString (egdCount ts) && egdCount ts == EvaluatorGluingDefect.egd os) "source EGD"
      require (tok[3]! == toString (bit (ts.all isZDRTriple)) && ts.all isZDRTriple == os.all EvaluatorGluingDefect.zdr) "source all ZDR"
      let d ← intField tok[7]!;let gd ← intField gt[5]!
      require (d == gd && d == deltaSum ts && d == EvaluatorGluingDefect.sumDelta os) "cross-table signed sum"
      let gap ← intField gt[4]!
      require (gap == (globalPassCount ts : Int)-(localCount : Int) && gap == d) "signed pass gap"
      let flags := ts.map isEGDTriple
      let flagText := if ts.isEmpty then "EMPTY" else String.intercalate "," (flags.map fun b => toString (bit b))
      require (tok[8]! == flagText && flags == os.map EvaluatorGluingDefect.nz) "occurrence flags"
      let deltas := ts.map fun t => PaperAE004.deltaEval t.e1 t.e2 t.eg
      let deltaText := if ts.isEmpty then "EMPTY" else String.intercalate "," (deltas.map toString)
      require (gt[6]! == deltaText && deltas == os.map EvaluatorGluingDefect.delta) "pointwise defects"
      for t in ts do
        require ((isGlobalFailureTriple t == true) == ((isNGDTriple t == true) || (isLRGRTriple t == true))) "pointwise failure split"
        require (!(isNGDTriple t && isLRGRTriple t)) "disjoint failure classes"
      row := row+1
  require (row == rows.size && row == gaps.size) "unused row"
  IO.println "E18 VERIFIED: 37449 source/Omega lists; failures = NGD + LRGR, disjoint classes, empty counts and witness guards on exact reused E6/E2 occurrence tables"
