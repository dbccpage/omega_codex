import Std

namespace ComputationReview.WitnessPayload

def pack (w x : List Bool) := List.replicate w.length true ++ false :: (w ++ x)

def strip (y : List Bool) :=
  ((y.dropWhile id).tail).drop (y.takeWhile id).length

theorem unpack (w x : List Bool) : strip (pack w x) = x := by
  simp [strip, pack, List.dropWhile_append_of_pos, List.takeWhile_append_of_pos]

theorem payload_readout {α : Type} (readout : List Bool → α) (w x : List Bool) :
    readout (strip (pack w x)) = readout x := by rw [unpack]

theorem wire_length (w x : List Bool) : (pack w x).length = 2 * w.length + 1 + x.length := by
  simp [pack]
  omega

theorem no_frame_length_decoder :
    ¬ ∃ f : List Bool → Nat, ∀ w x, f (strip (pack w x)) = (pack w x).length := by
  rintro ⟨f,h⟩
  have a := h [] []
  have b := h [true] []
  rw [unpack, wire_length] at a b
  simp at a b
  omega

end ComputationReview.WitnessPayload
