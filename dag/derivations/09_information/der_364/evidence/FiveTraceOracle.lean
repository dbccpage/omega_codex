import WitnessedDifference.LggrIFiveTrace
open WitnessedDifference.EvaluatorGluingDefect
open WitnessedDifference.LggrIFiveTrace

def fraction (r : Rat) : String := s!"{r.num}/{r.den}"

def main : IO Unit := do
  IO.println "trace\te1\te2\tlocal\teg\tdelta\tkind"
  for (t, i) in fixture.zipIdx do
    let kind := if delta t == -1 then "NGD" else if delta t == 0 then "ZDR" else "PGD"
    IO.println s!"{i+1}\t{b2n t.e1}\t{b2n t.e2}\t{b2n (loc t)}\t{b2n t.eg}\t{delta t}\t{kind}"
  IO.println s!"counts\t{fixture.length}\t{cnt loc fixture}\t{cnt gpass fixture}\t{sumDelta fixture}\t{cnt ngd fixture}"
  IO.println s!"rates\t{fraction localPassRate}\t{fraction globalPassRate}\t{fraction meanDefect}\t{fraction negativeDefectRate}"
