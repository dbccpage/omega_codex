import MUBFullBridge.MatrixEvidenceShard

/-! Reconstruct the transported matrices and the three derived arrays, then compare
every complex component against the independent Rust record for the same cell. -/
open Lean MUBFullBridge.MatrixEvidence

private def flatJson (d : Dense) : Json :=
  toJson (d.data.toList.flatMap fun row => row.toList.map fun (re, im) => [re, im])

def main (args : List String) : IO Unit := do
  let (source, exported, shard) ← match args with
    | [source, exported] => pure (source, exported, none)
    | [source, first, count, exported] =>
      let some first := first.toNat? | throw (IO.userError "invalid shard start")
      let some count := count.toNat? | throw (IO.userError "invalid shard count")
      pure (source, exported, some (first,count))
    | _ => throw (IO.userError "expected record export, or shard first count export")
  let .ok j := Json.parse (← IO.FS.readFile exported) | throw (IO.userError "invalid Rust JSON")
  let raw ← readShard source
  let p ← match shard with
    | none => IO.ofExcept (decodeMatrixEvidence raw)
    | some (first,count) =>
      let arc ← IO.ofExcept (j.getObjValAs? Nat "arc")
      let index ← IO.ofExcept (j.getObjValAs? Nat "row")
      let p ← IO.ofExcept (decodeMatrixShard raw arc first count index)
      if (decodeMatrixShard raw (arc+1) first count index).isOk ||
          (decodeMatrixShard (raw.extract 0 (raw.size-1)) arc first count index).isOk then
        throw (IO.userError "mismatched slot or truncated shard passed")
      pure p
  let fields := [("arc",toJson p.arc),("row",toJson p.index),("lo",toJson p.lo),("hi",toJson p.hi),
    ("selected",toJson p.selected),("deltaA",toJson p.bounds.deltaA),("roundA",toJson p.bounds.roundA),
    ("pA",toJson p.bounds.pA),("rhoAP",toJson p.bounds.rhoAP),("rhoAW",toJson p.bounds.rhoAW),
    ("pH",toJson p.bounds.pH),("rhoHP",toJson p.bounds.rhoHP),("rhoHV",toJson p.bounds.rhoHV),
    ("weights",toJson p.bounds.weights)]
  let mats := [("W",p.w),("PA",p.pA),("V",p.v),("PH",p.pH),("L",p.l),("A0",p.a0),
    ("H20",p.h20),("T",p.t),("Q",p.q)]
  for (key, value) in fields ++ mats.map (fun (key, d) => (key, flatJson d.packedCopy)) do
    if (j.getObjVal? key).toOption != some value then throw (IO.userError s!"Rust field {key} differs")
  IO.println s!"Verified 14 metadata fields and 9 matrices for arc {p.arc}, row {p.index}."
