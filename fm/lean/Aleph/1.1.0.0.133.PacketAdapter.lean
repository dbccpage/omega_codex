import Aleph.«1.1.0.0.117.Measurement»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/PacketAdapter.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Packet adapter and contextuality obstruction

This module formalizes a core-only measurement packet profile adapter and the
discrete Bell-CHSH deterministic bound on global evaluation tables.
-/

namespace WitnessedDifference.PacketAdapter

structure PacketProfile (X Measurand Result O : Type _) where
  measurandOf : X → Measurand
  bin : X → Result → O

def admissible {World Report Trace Measurand Indication Result Unit Reference Procedure : Type _}
    {X O : Type _} (prof : PacketProfile X Measurand Result O) (x : X)
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit Reference Procedure) : Prop :=
  M.measurand = prof.measurandOf x

def readout {World Report Trace Measurand Indication Result Unit Reference Procedure : Type _}
    {X O : Type _} (prof : PacketProfile X Measurand Result O) (x : X)
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit Reference Procedure) : O :=
  prof.bin x (M.calibratedValue (M.indication M.acceptedObservation.receipt.report))

def Backs {World Report Trace Measurand Indication Result Unit Reference Procedure : Type _}
    {X O : Type _} (prof : PacketProfile X Measurand Result O)
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit Reference Procedure) (x : X) (o : O) : Prop :=
  M.measurand = prof.measurandOf x ∧
  M.acceptedObservation.receipt.status = EvaluationStatus.accept ∧
  readout prof x M = o

theorem backs_iff {World Report Trace Measurand Indication Result Unit Reference Procedure : Type _}
    {X O : Type _} (prof : PacketProfile X Measurand Result O)
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit Reference Procedure) (x : X) (o : O) :
    Backs prof M x o ↔ admissible prof x M ∧ readout prof x M = o := by
  constructor
  · rintro ⟨hm, -, ho⟩; exact ⟨hm, ho⟩
  · rintro ⟨hm, ho⟩; exact ⟨hm, M.acceptedObservation.accepted, ho⟩

theorem measurement_packet_adapter {World Report Trace Measurand Indication Result Unit Reference Procedure : Type _}
    {X O : Type _} (prof : PacketProfile X Measurand Result O)
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit Reference Procedure)
    (x : X) (o : O) (h : Backs prof M x o) :
    admissible prof x M ∧ readout prof x M = o := (backs_iff prof M x o).1 h

def bellCHSH (a1 a2 b1 b2 : Int) : Int :=
  a1 * b1 + a1 * b2 + a2 * b1 - a2 * b2

theorem bell_chsh_deterministic_bound (a1 a2 b1 b2 : Int)
    (ha1 : a1 = 1 ∨ a1 = -1) (ha2 : a2 = 1 ∨ a2 = -1)
    (hb1 : b1 = 1 ∨ b1 = -1) (hb2 : b2 = 1 ∨ b2 = -1) :
    -2 ≤ bellCHSH a1 a2 b1 b2 ∧ bellCHSH a1 a2 b1 b2 ≤ 2 := by
  unfold bellCHSH
  rcases ha1 with rfl | rfl <;>
  rcases ha2 with rfl | rfl <;>
  rcases hb1 with rfl | rfl <;>
  rcases hb2 with rfl | rfl <;> decide

theorem contextuality_is_a_missing_global_table :
    (∀ a1 a2 b1 b2 : Int,
      (a1 = 1 ∨ a1 = -1) → (a2 = 1 ∨ a2 = -1) →
      (b1 = 1 ∨ b1 = -1) → (b2 = 1 ∨ b2 = -1) →
      bellCHSH a1 a2 b1 b2 ≤ 2) ∧
    (let pr_S := 1 + 1 + 1 - (-1); pr_S = 4 ∧ ¬ (4 ≤ 2)) := by
  refine ⟨fun a1 a2 b1 b2 ha1 ha2 hb1 hb2 => (bell_chsh_deterministic_bound a1 a2 b1 b2 ha1 ha2 hb1 hb2).2, ?_⟩
  decide

end WitnessedDifference.PacketAdapter
