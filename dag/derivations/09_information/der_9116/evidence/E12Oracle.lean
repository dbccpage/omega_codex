import WitnessedDifference.LggrIDiagnosticQuotient
open WitnessedDifference LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source
open LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source

def point (i : Nat) : EvalTriple := ⟨i/4%2 == 1,i/2%2 == 1,i%2 == 1⟩
def sq (i : Nat) : SourceQuotient := OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference (point i)
def oq (i : Nat) : OmegaQuotient := Quotient.mk omegaDiagnosticSetoid (toOmega (point i))
def sourceDiag : SourceQuotient → Bool × Bool := Quotient.lift
  (fun x => (isLocalGreenTriple x,isGlobalGreenTriple x))
  (by intro x y h; exact Prod.ext ((diagnostic_dashboard_zero_iff_same_local_and_global x y).mp h).1 ((diagnostic_dashboard_zero_iff_same_local_and_global x y).mp h).2)
def omegaDiag : OmegaQuotient → Bool × Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor omegaDiagnosticSetoid EvaluatorGluingDefect.diagClass (fun _ _ h => h)
def sc (q : SourceQuotient) : Nat :=
  let (l,g) := sourceDiag q
  if l then (if g then 7 else 6) else (if g then 1 else 0)
def tc (q : OmegaQuotient) : Nat :=
  let (l,g) := omegaDiag q
  if l then (if g then 0 else 1) else (if g then 2 else 3)
def b (v : Bool) : Nat := if v then 1 else 0
def require (v : Bool) (label : String) : IO Unit := if v then pure () else throw (IO.userError label)
def targetSame (i j : Nat) : Bool := EvaluatorGluingDefect.diagClass (toOmega (point i)) == EvaluatorGluingDefect.diagClass (toOmega (point j))
def val (code i : Nat) : Nat := code / 2^i % 2
def fields (p : DefectPacket) : List String := [toString p.delta,toString (b p.ngd),toString (b p.pgd),toString (b p.zdr),toString (b p.egd)]

def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let raw ← IO.FS.readFile file
  let rows := ((raw.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 328) "row coverage"
  let mut row := 0
  for i in List.range 8 do
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 14 && tok[0]! == "C" && tok[1]! == toString i && tok[2]! == toString (7-i)) "carrier identity"
    require (tok[3]! == toString (sc (sq i))) "source class"
    require (tok[4]! == toString (tc (toOmegaQuotient (sq i))) && tc (toOmegaQuotient (sq i)) == tc (oq i)) "target class"
    require (tok[5]! == toString (sc (fromOmegaQuotient (toOmegaQuotient (sq i)))) && sc (fromOmegaQuotient (oq i)) == sc (sq i)) "source roundtrip"
    require (tok[6]! == toString (tc (toOmegaQuotient (fromOmegaQuotient (oq i))))) "target roundtrip"
    require (tok[7]! == toString (b (sourceDiag (sq i)).1) && (sourceDiag (sq i)).1 == (omegaDiag (toOmegaQuotient (sq i))).1) "local readout"
    require (tok[8]! == toString (b (sourceDiag (sq i)).2) && (sourceDiag (sq i)).2 == (omegaDiag (toOmegaQuotient (sq i))).2) "global readout"
    let p := defectPacket (point i)
    require (sourceFactor (sq i) == p && omegaFactor (toOmegaQuotient (sq i)) == p && omegaPacket (toOmega (point i)) == p &&
      sourceFactor (fromOmegaQuotient (oq i)) == p && omegaFactor (toOmegaQuotient (fromOmegaQuotient (oq i))) == p) "quotient packet factors"
    let f := (fields p).toArray
    for k in List.range 5 do require (tok[k+9]! == f[k]!) "full packet"
    row := row+1
  for i in List.range 8 do
    for j in List.range 8 do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 7 && tok[0]! == "P" && tok[1]! == toString i && tok[2]! == toString j) "pair identity"
      let sr := sameDiagnosticDashboardDiff (point i) (point j)
      let tr := targetSame i j
      require (tok[3]! == toString (b sr) && tok[4]! == toString (b tr) && sr == tr && sr == (sc (sq i) == sc (sq j)) && sr == (tc (toOmegaQuotient (sq i)) == tc (toOmegaQuotient (sq j)))) "pair relation"
      let coarse := LggrILocalQuotient.Source.sameLocalGreenDiff (point i) (point j)
      require (tok[5]! == toString (b coarse) && (!sr || coarse)) "coarse refinement"
      require (tok[6]! == toString (b (defectPacket (point i) == defectPacket (point j)))) "packet equality"
      row := row+1
  let carrier := List.range 8
  let mut descending := 0
  for code in List.range 256 do
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 6 && tok[0]! == "B" && tok[1]! == toString code) "readout identity"
    let v := val code
    let sourceCongruent := carrier.all fun i => carrier.all fun j => !(sameDiagnosticDashboardDiff (point i) (point j)) || v i == v j
    let targetCongruent := carrier.all fun i => carrier.all fun j => !(targetSame i j) || v i == v j
    let sourceFactorCheck := carrier.all fun i => v (sc (sq i)) == v i
    let targetFactorCheck := carrier.all fun i => v (7-tc (toOmegaQuotient (sq i))) == v i
    let results := [sourceCongruent,sourceFactorCheck,targetCongruent,targetFactorCheck]
    for k in List.range 4 do require (tok[k+2]! == toString (b results[k]!) && results[k]! == sourceCongruent) "factor decision"
    if sourceCongruent then descending := descending+1
    row := row+1
  require (descending == 16 && row == rows.size) "factor census"
  IO.println "E12 VERIFIED: 8 full packets; 64 pairs; 256 Boolean readouts; actual source/Omega quotient factors and both maps"
