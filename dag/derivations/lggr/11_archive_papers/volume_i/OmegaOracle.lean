import WitnessedDifference.EvaluatorGluingDefect

/- Executable cross-check only. This evaluates Omega's existing definitions;
   it introduces no theorem and does not certify real-valued kernels. -/
open WitnessedDifference.EvaluatorGluingDefect

def triples : List EvalTriple := [
  ⟨false, false, false⟩, ⟨false, false, true⟩,
  ⟨false, true, false⟩, ⟨false, true, true⟩,
  ⟨true, false, false⟩, ⟨true, false, true⟩,
  ⟨true, true, false⟩, ⟨true, true, true⟩]

def samples : Nat → List (List EvalTriple)
  | 0 => [[]]
  | n + 1 => (samples n).flatMap fun tail => triples.map fun t => t :: tail

def row (s : List EvalTriple) : String :=
  String.intercalate "," ([s.length, cnt loc s, cnt gpass s, cnt ngd s,
    cnt pgd s, cnt zdr s, egd s].map toString ++ [toString (sumDelta s), toString (cnt lrgr s)])

#eval do
  for n in [0, 1, 2, 3] do
    for s in samples n do
      IO.println (row s)
