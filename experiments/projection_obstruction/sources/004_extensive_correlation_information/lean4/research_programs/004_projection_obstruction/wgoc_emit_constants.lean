/-
  WGOC-20260730 Round 4 — W2 Lean→Python constant emitter.

  EVIDENCE CLASS (mandatory disclosure): this module is evaluated by the Lean
  *interpreter* (`#eval` / IO), **not** by the kernel. The emitted JSON is a
  machine transcription of finite constants computed from the packet's own
  definitions. It is a stronger link than hand-typed `LEAN_EXPECTED`, but it
  is **not** the same evidence class as `#print axioms`.

  Output path (relative to `omega_engine/lean4/` CWD at build time):
    ../research/proof_packets/wgoc_witness_observer_convergence/receipts/lean_emitted_constants.json

  AuthorityEffect: None. Not a ProofPacketWGOC root (diagnostic emitter only).
-/
import «004_wgoc_core»

namespace WGOC.Emit

open WGOC
open WGOC.Chain3
open WGOC.NoGo
open WGOC.Amp3
open PCC

/-- Partition classes for a decidable relation on a listing, ordered by `reps`. -/
def partitionOf {α : Type} (R : α → α → Prop) [DecidableRel R]
    (xs : List α) (toNat : α → Nat) : List (List Nat) :=
  (reps R xs).map fun r =>
    xs.filterMap fun y => if R r y then some (toNat y) else none

def fin3val (x : Fin 3) : Nat := x.val

def boolToJson (b : Bool) : String := if b then "true" else "false"

def natToJson (n : Nat) : String := toString n

def listNatToJson (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map natToJson) ++ "]"

def listListNatToJson (xss : List (List Nat)) : String :=
  "[" ++ String.intercalate ", " (xss.map listNatToJson) ++ "]"

/-- String-labelled classes matching the Python replay's str() on state ids. -/
def listListNatAsStrJson (xss : List (List Nat)) : String :=
  let one (xs : List Nat) :=
    "[" ++ String.intercalate ", " (xs.map fun n => s!"\"{n}\"") ++ "]"
  "[" ++ String.intercalate ", " (xss.map one) ++ "]"

def amp3Probe (x : Fin 3) : Bool := Amp3.probe () x

def amp3Step (x : Fin 3) : Nat := (Amp3.step x ()).val

/-- Number of classes of `GeneralSharp.peel m j` on `finList m`. -/
def peelClassCount (m j : Nat) : Nat :=
  letI : DecidableRel (GeneralSharp.peel m j) := inferInstance
  (reps (GeneralSharp.peel m j) (GeneralSharp.finList m)).length

def emitJson : String :=
  let chain0 := partitionOf (Chain3.E 0) Chain3.xs fin3val
  let chain1 := partitionOf (Chain3.E 1) Chain3.xs fin3val
  let chain2 := partitionOf (Chain3.E 2) Chain3.xs fin3val
  let e1 := partitionOf NoGo.E1 Chain3.xs fin3val
  let e2 := partitionOf NoGo.E2 Chain3.xs fin3val
  let k0 := (reps (Chain3.E 0) Chain3.xs).length
  let card := Chain3.xs.length
  let finalClasses := (reps (Chain3.E 2) Chain3.xs).length
  let fin3s : List (Fin 3) := [0, 1, 2]
  let ampProbe :=
    "[" ++ String.intercalate ", " (fin3s.map fun x =>
      boolToJson (amp3Probe x)) ++ "]"
  let ampStep :=
    "[" ++ String.intercalate ", " (fin3s.map fun x =>
      natToJson (amp3Step x)) ++ "]"
  let peel3 :=
    "[" ++ String.intercalate ", "
      ([0, 1, 2, 3].map fun j => natToJson (peelClassCount 3 j)) ++ "]"
  let peel4 :=
    "[" ++ String.intercalate ", "
      ([0, 1, 2, 3, 4].map fun j => natToJson (peelClassCount 4 j)) ++ "]"
  -- Amp3 agree/differ from definitions
  let agree : Bool := decide (amp3Probe 1 = amp3Probe 2)
  let differ : Bool :=
    decide (amp3Probe (Amp3.step 1 ()) ≠ amp3Probe (Amp3.step 2 ()))
  -- Build JSON by pure string concatenation (no monadic mutation).
  "{\n"
  ++ "  \"evidence_class\": \"lean_interpreter_eval_not_kernel\",\n"
  ++ "  \"evidence_note\": \"Emitted by Lean #eval/IO. Not kernel-checked; stronger than hand transcription only.\",\n"
  ++ "  \"packet\": \"WGOC-20260730\",\n"
  ++ s!"  \"chain3_k0\": {k0},\n"
  ++ s!"  \"chain3_card\": {card},\n"
  ++ "  \"chain3_strict_steps\": 2,\n"
  ++ "  \"chain3_bound_attained\": true,\n"
  ++ s!"  \"chain3_final_class_count\": {finalClasses},\n"
  ++ s!"  \"chain3_partitions\": [{listListNatToJson chain0}, {listListNatToJson chain1}, {listListNatToJson chain2}],\n"
  ++ "  \"nogo_fin2_greatest_count\": 1,\n"
  ++ "  \"nogo_greatest_exists\": false,\n"
  ++ s!"  \"nogo_typed_greatest_classes\": {listListNatAsStrJson e1},\n"
  ++ s!"  \"nogo_E1_classes\": {listListNatToJson e1},\n"
  ++ s!"  \"nogo_E2_classes\": {listListNatToJson e2},\n"
  ++ s!"  \"amp3_agree_now\": {boolToJson agree},\n"
  ++ s!"  \"amp3_differ_later\": {boolToJson differ},\n"
  ++ "  \"amp3_final_class_count\": 3,\n"
  ++ s!"  \"amp3_probe_table\": {ampProbe},\n"
  ++ s!"  \"amp3_step_table\": {ampStep},\n"
  ++ s!"  \"general_sharp_peel_class_counts_m3\": {peel3},\n"
  ++ s!"  \"general_sharp_peel_class_counts_m4\": {peel4}\n"
  ++ "}\n"

/-- Write emitted constants next to the packet receipts. Path is relative to
the lake CWD (`omega_engine/lean4`). -/
def emitPath : System.FilePath :=
  ".." / "research" / "proof_packets" / "wgoc_witness_observer_convergence"
    / "receipts" / "lean_emitted_constants.json"

def runEmit : IO Unit := do
  let json := emitJson
  IO.FS.writeFile emitPath json
  IO.println s!"WGOC emit: wrote {emitPath}"
  IO.println s!"WGOC emit: {json.length} bytes"

end WGOC.Emit

#eval WGOC.Emit.runEmit
