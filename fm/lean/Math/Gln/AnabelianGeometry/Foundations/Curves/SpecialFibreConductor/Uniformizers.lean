import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Approximation
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
section P
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L}
theorem valuation_const_eq_one {c : κ} (hc : c ≠ 0) : W.1.valuation (algebraMap κ L c) = 1 := by
  refine le_antisymm (vle (W.2.1 c)) ?_
  have h1 : W.1.valuation (algebraMap κ L c) * W.1.valuation (algebraMap κ L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  calc (1 : _) = _ := h1.symm
    _ ≤ W.1.valuation (algebraMap κ L c) * 1 := mul_le_mul' (le_refl _) (vle (W.2.1 _))
    _ = _ := mul_one _
theorem val_uniq {f : L} {c c' : κ} (h : Val W f c) (h' : Val W f c') : c = c' := by
  by_contra hne
  unfold Val PadicSections.V.IsValueAtPlace at h h'
  have e : algebraMap κ L (c - c') = (f - algebraMap κ L c') - (f - algebraMap κ L c) := by rw [map_sub]; ring
  have : W.1.valuation (algebraMap κ L (c - c')) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h' h)
  rw [valuation_const_eq_one (sub_ne_zero.2 hne)] at this; exact lt_irrefl _ this
theorem val_mul {f g : L} {c d : κ} (hf : Val W f c) (hg : Val W g d) (hgm : g ∈ W.1) : Val W (f * g) (c * d) := by
  unfold Val PadicSections.V.IsValueAtPlace at *
  have e : f * g - algebraMap κ L (c * d) = (f - algebraMap κ L c) * g + algebraMap κ L c * (g - algebraMap κ L d) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (by simpa using mul_le_mul' (le_refl _) (vle hgm)) hf
  · rw [map_mul]; exact lt_of_le_of_lt (by simpa using mul_le_mul' (vle (W.2.1 c)) (le_refl _)) hg
theorem val_pow {f : L} {c : κ} (hf : Val W f c) (hm : f ∈ W.1) : ∀ n : ℕ, Val W (f ^ n) (c ^ n)
  | 0 => by unfold Val PadicSections.V.IsValueAtPlace; simp
  | n + 1 => by rw [pow_succ, pow_succ]; exact val_mul (val_pow hf hm n) hf hm
theorem val_inv {f : L} {c : κ} (hf : Val W f c) (hc : c ≠ 0) (hm : f⁻¹ ∈ W.1) : Val W f⁻¹ c⁻¹ := by
  have hf0 : f ≠ 0 := by
    rintro rfl; unfold Val PadicSections.V.IsValueAtPlace at hf
    rw [zero_sub, Valuation.map_neg, valuation_const_eq_one hc] at hf; exact lt_irrefl _ hf
  unfold Val PadicSections.V.IsValueAtPlace at *
  have e : f⁻¹ - algebraMap κ L c⁻¹ = -((f - algebraMap κ L c) * f⁻¹ * algebraMap κ L c⁻¹) := by
    have hc' : algebraMap κ L c ≠ 0 := (_root_.map_ne_zero _).2 hc
    rw [map_inv₀]; field_simp; ring
  rw [e, Valuation.map_neg, map_mul, map_mul]
  calc _ ≤ W.1.valuation (f - algebraMap κ L c) * 1 * 1 := mul_le_mul' (mul_le_mul' (le_refl _) (vle hm)) (vle (W.2.1 _))
    _ < 1 := by simpa using hf
theorem val_zero_of_lt {f : L} (h : W.1.valuation f < 1) : Val W f 0 := by
  unfold Val PadicSections.V.IsValueAtPlace; simpa using h
theorem unif_mul {x y : L} (hx : IsUnif W x) (hy : W.1.valuation y = 1) : IsUnif W (x * y) := by
  refine ⟨by rw [map_mul, hy, mul_one]; exact hx.1, fun a ha => ?_⟩
  rw [map_mul, hy, mul_one]; exact hx.2 a ha
end P
end ZeroSetFiniteness
end PadicSections.G.LocalCurveModels
