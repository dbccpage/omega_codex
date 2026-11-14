import WitnessedDifference.LggrIOneBitReconstruction
open WitnessedDifference LggrIOneBitReconstruction LggrIOneBitReconstruction.Source
open LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source

def point (i : Nat) : EvalTriple := ⟨i/4%2 == 1,i/2%2 == 1,i%2 == 1⟩
def b (v : Bool) : Nat := if v then 1 else 0
def require (v : Bool) (label : String) : IO Unit := if v then pure () else throw (IO.userError label)
def fields (p : DefectPacket) : List String := [toString p.delta,toString (b p.ngd),toString (b p.pgd),toString (b p.zdr),toString (b p.egd)]
def sq (i : Nat) : SourceQuotient := OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference (point i)
def rawPacket (delta : Int) (flags : Nat) : DefectPacket := ⟨delta,flags%2 == 1,flags/2%2 == 1,flags/4%2 == 1,flags/8%2 == 1⟩
def admission (p : DefectPacket) (bit localSide omegaSide : Bool) : Int :=
  let ps := fun i => if omegaSide then omegaPacket (toOmega (point i)) else defectPacket (point i)
  let loc := fun i => if omegaSide then EvaluatorGluingDefect.loc (toOmega (point i)) else isLocalGreenTriple (point i)
  let glo := fun i => if omegaSide then (toOmega (point i)).eg else isGlobalGreenTriple (point i)
  if !((List.range 8).any fun i => ps i == p) then -2 else
    match (List.range 8).find? (fun i => ps i == p && (if localSide then loc i else glo i) == bit) with
    | none => -1
    | some i => Int.ofNat (2*b (loc i)+b (glo i))

def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let raw ← IO.FS.readFile file
  let rows := ((raw.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 8264) "row coverage"
  let mut row := 0
  for i in List.range 8 do
    let x := point i
    let ox := toOmega x
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 16 && tok[0]! == "C" && tok[1]! == toString i && tok[2]! == toString (7-i)) "carrier identity"
    let l := isLocalGreenTriple x; let g := isGlobalGreenTriple x
    require (tok[3]! == toString (b l) && l == EvaluatorGluingDefect.loc ox) "local verdict"
    require (tok[4]! == toString (b g) && g == ox.eg) "global verdict"
    let p := defectPacket x
    let f := (fields p).toArray
    for k in List.range 5 do require (tok[5+k]! == f[k]!) "full packet"
    let dl := admission p l true false; let dg := admission p g false false
    require (tok[10]! == toString dl && dl == Int.ofNat (2*b l+b g)) "local reconstruction"
    require (tok[11]! == toString dg && dg == dl) "global reconstruction"
    let sl := sourceLocalFactor (sq i); let sg := sourceGlobalFactor (sq i)
    let tl := omegaLocalFactor (toOmegaQuotient (sq i)); let tg := omegaGlobalFactor (toOmegaQuotient (sq i))
    require (sl == defectPacketWithLocal x && sl == (p,l) && tok[12]! == toString (b sl.2)) "source local factor"
    require (sg == defectPacketWithGlobal x && sg == (p,g) && tok[13]! == toString (b sg.2)) "source global factor"
    require (tl == omegaPacketWithLocal ox && tl == sl && tok[14]! == toString (b tl.2)) "target local factor"
    require (tg == omegaPacketWithGlobal ox && tg == sg && tok[15]! == toString (b tg.2)) "target global factor"
    row := row+1
  let mut equalPairs := 0
  for i in List.range 8 do
    for j in List.range 8 do
      let x := point i;let y := point j
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 7 && tok[0]! == "P" && tok[1]! == toString i && tok[2]! == toString j) "pair identity"
      let sl := defectPacketWithLocal x == defectPacketWithLocal y
      let sg := defectPacketWithGlobal x == defectPacketWithGlobal y
      let sd := sameDiagnosticDashboardDiff x y
      let td := EvaluatorGluingDefect.diagClass (toOmega x) == EvaluatorGluingDefect.diagClass (toOmega y)
      require (tok[3]! == toString (b sl) && sl == sd && sl == (omegaPacketWithLocal (toOmega x) == omegaPacketWithLocal (toOmega y))) "local pair equivalence"
      require (tok[4]! == toString (b sg) && sg == sd && sg == (omegaPacketWithGlobal (toOmega x) == omegaPacketWithGlobal (toOmega y))) "global pair equivalence"
      require (tok[5]! == toString (b sd)) "source diagnostic relation"
      require (tok[6]! == toString (b td) && td == sd) "target diagnostic relation"
      if sd then equalPairs := equalPairs+1
      row := row+1
  require (equalPairs == 20) "pair census"
  let mut acceptedLocal := 0;let mut acceptedGlobal := 0
  for k in List.range 256 do
    let delta := Int.ofNat k-128
    for flags in List.range 16 do
      for bitN in List.range 2 do
        let bit := bitN == 1
        let tok := (rows[row]!.splitOn " ").toArray
        require (tok.size == 6 && tok[0]! == "A" && tok[1]! == toString delta && tok[2]! == toString flags && tok[3]! == toString bitN) "admission identity"
        let p := rawPacket delta flags
        let l := admission p bit true false;let g := admission p bit false false
        require (tok[4]! == toString l && l == admission p bit true true) "local admission"
        require (tok[5]! == toString g && g == admission p bit false true) "global admission"
        if l >= 0 then acceptedLocal := acceptedLocal+1
        if g >= 0 then acceptedGlobal := acceptedGlobal+1
        row := row+1
  require (acceptedLocal == 4 && acceptedGlobal == 4 && row == rows.size) "admission census"
  IO.println "E14 VERIFIED: both one-bit reconstructions; actual source/Omega quotient factors; 64 pairs; 8192 packet/bit inputs"
