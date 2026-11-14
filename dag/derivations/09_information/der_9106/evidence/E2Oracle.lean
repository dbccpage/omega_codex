import WitnessedDifference.LggrICountGap
open WitnessedDifference
open LggrIMetricDefinitions
open LggrICountGap

def sample (n code : Nat) : List LggrIMetricDefinitions.Source.EvalTriple :=
  (List.range n).map fun k =>
    let v := code / 8^k
    ⟨v / 4 % 2 == 1,v / 2 % 2 == 1,v % 2 == 1⟩
def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError label)
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected one fresh Rust table")
  let text ← IO.FS.readFile file
  let rows := ((text.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 37449) "sample coverage"
  let mut row := 0
  for n in List.range 6 do
    for code in List.range (8^n) do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 7 && tok[0]! == toString n && tok[1]! == toString code) "sample identity/order"
      let ts := sample n code
      let os := ts.map toOmega
      let l := LggrICountGap.Source.localPassCount ts
      let g := LggrICountGap.Source.globalPassCount ts
      let ds := LggrICountGap.Source.deltaSum ts
      let gap : Int := (g : Int) - (l : Int)
      require (tok[2]! == toString l && l == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.loc os) s!"local count {row}"
      require (tok[3]! == toString g && g == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gpass os) s!"global count {row}"
      require (tok[4]! == toString gap) s!"integer gap {row}"
      require (tok[5]! == toString ds && ds == EvaluatorGluingDefect.sumDelta os) s!"defect sum {row}"
      let deltas := ts.map fun t => PaperAE004.deltaEval t.e1 t.e2 t.eg
      let pointwise := if ts.isEmpty then "EMPTY" else String.intercalate "," (deltas.map toString)
      require (tok[6]! == pointwise) s!"pointwise defects {row}"
      row := row+1
  require (row == rows.size) "unused comparison row"
  IO.println "E2 VERIFIED: 37449 samples including empty; source and Omega counts, integer gaps and pointwise sums agree"
