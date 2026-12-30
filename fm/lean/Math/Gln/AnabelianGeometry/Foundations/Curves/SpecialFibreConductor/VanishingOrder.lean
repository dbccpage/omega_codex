import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.ReductionTranscendental
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
section P
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L]
def VanishesToOrder₃ (W : HPlace κ L) (K : ℕ) (f : L) : Prop := ∀ s, IsUnif W s → W.1.valuation f ≤ W.1.valuation s ^ K
variable {W : HPlace κ L} {K : ℕ}
theorem vle {f : L} (h : f ∈ W.1) : W.1.valuation f ≤ 1 := (W.1.valuation_le_one_iff _).2 h
theorem vanishesToOrder_zero₂ : VanishesToOrder₃ W K 0 := fun s _ => by simp
theorem vanishesToOrder_add₂ {f g : L} (hf : VanishesToOrder₃ W K f) (hg : VanishesToOrder₃ W K g) : VanishesToOrder₃ W K (f + g) := fun s hs =>
  Valuation.map_add_le _ (hf s hs) (hg s hs)
theorem vanishesToOrder_neg₂ {f : L} (hf : VanishesToOrder₃ W K f) : VanishesToOrder₃ W K (-f) := fun s hs => by rw [Valuation.map_neg]; exact hf s hs
theorem vanishesToOrder_sub₂ {f g : L} (hf : VanishesToOrder₃ W K f) (hg : VanishesToOrder₃ W K g) : VanishesToOrder₃ W K (f - g) := by
  rw [sub_eq_add_neg]; exact vanishesToOrder_add₂ hf (vanishesToOrder_neg₂ hg)
theorem vanishesToOrder_mul_right {f g : L} (hf : VanishesToOrder₃ W K f) (hg : g ∈ W.1) : VanishesToOrder₃ W K (f * g) := fun s hs => by
  rw [map_mul]; simpa using mul_le_mul' (hf s hs) (vle hg)
theorem vanishesToOrder_mul_left {f g : L} (hg : g ∈ W.1) (hf : VanishesToOrder₃ W K f) : VanishesToOrder₃ W K (g * f) := by
  rw [mul_comm]; exact vanishesToOrder_mul_right hf hg
theorem vanishesToOrder_zero_of_mem {f : L} (h : f ∈ W.1) : VanishesToOrder₃ W 0 f := fun s _ => by rw [pow_zero]; exact vle h
theorem vanishesToOrder_pow {f : L} (h : W.1.valuation f < 1) : VanishesToOrder₃ W K (f ^ K) := fun s hs => by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (hs.2 f h) K
theorem val_mul_one {f g : L} (hf : Val W f 1) (hg : Val W g 1) (hg' : g ∈ W.1) : Val W (f * g) 1 := by
  unfold Val PadicSections.V.IsValueAtPlace at *
  rw [map_one] at *
  have e : f * g - 1 = (f - 1) * g + (g - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hg)
  rw [map_mul]; exact lt_of_le_of_lt (by simpa using mul_le_mul' (le_refl _) (vle hg')) hf
theorem val_mul_zero {f g : L} (hf : Val W f 0) (hg : g ∈ W.1) : Val W (f * g) 0 := by
  unfold Val PadicSections.V.IsValueAtPlace at *
  rw [map_zero, sub_zero] at *
  rw [map_mul]; exact lt_of_le_of_lt (by simpa using mul_le_mul' (le_refl _) (vle hg)) hf
end P
end ZeroSetFiniteness
end PadicSections.G.LocalCurveModels
