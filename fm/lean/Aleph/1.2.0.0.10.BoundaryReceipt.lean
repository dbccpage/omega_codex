import AdmissionReplay

/-!
# Aleph.«1.2.0.0.10.BoundaryReceipt»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/BoundaryReceipt.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.10.BoundaryReceipt` is a filing address.
-/


namespace WitnessedDifference.BoundaryReceipt

open OmegaCodex.AdmissionReplay OmegaCodex.MinimalSeparation
open WitnessedDifference.GenerativeHistoryCompression

inductive Receipt where
  | mark
  deriving DecidableEq

def markBytes : List UInt8 := [0x3C, 0x3E]

def receive (frame : List UInt8) : Option Receipt :=
  if frame = markBytes then some .mark else none

def receiptEvent (_ : Receipt) : PresentedEvent := .supply "<>"

def receiveEvent (frame : List UInt8) : Option PresentedEvent :=
  (receive frame).map receiptEvent

theorem receive_exact (frame : List UInt8) :
    receive frame = some .mark ↔ frame = markBytes := by
  unfold receive
  by_cases h : frame = markBytes
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro bad
      nomatch bad
    · intro eq
      exact False.elim (h eq)

theorem received_event_exact (frame : List UInt8) :
    receiveEvent frame = some (.supply "<>") ↔ frame = markBytes := by
  unfold receiveEvent receive
  by_cases h : frame = markBytes
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro bad
      nomatch bad
    · intro eq
      exact False.elim (h eq)

theorem refused_frame_emits_nothing {frame : List UInt8} (h : frame ≠ markBytes) :
    receiveEvent frame = none := by
  unfold receiveEvent receive
  rw [if_neg h]
  rfl

theorem receipt_prefixed_replay (receipt : Receipt) (initial : Regime4)
    (suffix : List PresentedEvent) :
    replay presentedStep (receiptEvent receipt :: suffix) initial =
      replay presentedStep suffix initial := rfl

end WitnessedDifference.BoundaryReceipt
