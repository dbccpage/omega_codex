import DetectorRecovery
namespace LggrDetectorOracle
open PaperAE004 LggrDetectorRecovery

def triple (i : Nat) : EvalTriple := ⟨i%2==1,(i/2)%2==1,(i/4)%2==1⟩
def sample (n code : Nat) : List EvalTriple := (List.range n).map (fun k => triple ((code / 8^k)%8))
def flag (b : Bool) : Nat := if b then 1 else 0

def run : IO Unit := do
  for n in List.range 5 do
    for code in List.range (8^n) do
      let ts := sample n code
      let os := ts.map toOmega
      let ng := classCount isNGDTriple ts
      let pg := classCount isPGDTriple ts
      let lr := lrgrCount ts
      let eg := egdCount ts
      let fail := globalFailureCount ts
      let pass := globalPassCount ts
      let ong := WitnessedDifference.EvaluatorGluingDefect.cnt WitnessedDifference.EvaluatorGluingDefect.ngd os
      let opg := WitnessedDifference.EvaluatorGluingDefect.cnt WitnessedDifference.EvaluatorGluingDefect.pgd os
      let olr := WitnessedDifference.EvaluatorGluingDefect.cnt WitnessedDifference.EvaluatorGluingDefect.lrgr os
      let oeg := WitnessedDifference.EvaluatorGluingDefect.egd os
      let ofail := WitnessedDifference.EvaluatorGluingDefect.cnt WitnessedDifference.EvaluatorGluingDefect.gfail os
      let green := ts.all isLocalGreenTriple
      let aligned := ts.all (fun t => decide (deltaEval t.e1 t.e2 t.eg = 0))
      IO.println s!"{n} {code} {ng} {pg} {lr} {eg} {fail} {pass} {ong} {opg} {olr} {oeg} {ofail} {flag green} {flag aligned}"
#eval run
end LggrDetectorOracle
