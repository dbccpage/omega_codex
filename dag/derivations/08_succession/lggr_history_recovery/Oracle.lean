import HistoryRecovery

open WitnessedDifference
open PrefixEndpointAdmissibility

private def firstBad (B x : Int) : Nat → List Int → Option Nat
  | _, [] => none
  | i, y::ys => if ComponentReports.qabs (y-x) > B then some i else firstBad B x (i+1) ys

private def alerts (B : Int) : Int → Bool → List Int → List Bool
  | _, _, [] => []
  | total, latched, d::ds =>
    let t := total+d
    let a := latched || decide (ComponentReports.qabs t > B)
    a :: alerts B t a ds

private def die (s : String) : IO α := throw (IO.userError s)
private def integer (s : String) : IO Int :=
  match s.toInt? with | some v => pure v | none => die "bad integer"

private def verify (line : String) : IO Unit := do
  let parts := line.splitOn " "
  match parts with
  | _id::nS::bS::sS::rest =>
    let n ← match nS.toNat? with | some v => pure v | none => die "bad length"
    let B ← integer bS
    let S ← integer sS
    let H ← (rest.take n).mapM integer
    if H.length != n then die "short history"
    let x := H.headD 0
    let signed := signedReport H
    let unsigned := unsignedReport H
    let delta := endpoint H-x
    let localOk := (H.zip H.tail).all (fun (a,b) => ComponentReports.qabs (b-a) ≤ S)
    let ep := endpointQuery B H
    let pre := H.all (fun y => ComponentReports.qabs (y-x) ≤ B)
    let first := firstBad B x 0 H
    let sourceSigned := match H with | [] => [] | a::xs => LggrVIII.stepDiffs a xs
    if sourceSigned != signed || LggrVIII.unsignedHistoryReport H != unsigned then
      die "source report correspondence"
    if LggrVIII.sumInt sourceSigned != sumInt signed || LggrVIII.historyEndpoint H != endpoint H then
      die "source telescope correspondence"
    if B == 1 && LggrVIII.endpointHistoryQuery H != ep then die "source query correspondence"
    let sourcePrefix := H.all (fun y => LggrVIII.absInt (y-x) ≤ B)
    if sourcePrefix != pre then die "source prefix correspondence"
    let firstInt : Int := match first with | none => -1 | some i => Int.ofNat i
    let expected := [toString (sumInt signed),toString delta,toString localOk,
      toString ep,toString pre,toString firstInt] ++
      signed.map toString ++ unsigned.map toString ++ (alerts B 0 false signed).map toString
    if rest.drop n != expected then die s!"history mismatch {_id} expected {expected} got {rest.drop n}"
  | _ => die "bad row"

def main (args : List String) : IO Unit := do
  let [path] := args | die "one comparison table required"
  let raw ← IO.FS.readFile path
  let rows := (raw.splitOn "\n").filter (· != "")
  for row in rows do verify row
  IO.println s!"HISTORY_VERIFIED {rows.length}"
