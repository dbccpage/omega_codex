import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.LocalFields.BoundedOrbits.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.Main
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.DivisorValuation
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularityCriterion
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.UltrafilterValuesUnderAction
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

section V
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₇ (A : ValuationSubring F) (a : F) : A.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ A := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, false_or]
    rw [← A.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : A.valuation a ≠ 0 := by simpa using ha
    constructor
    · intro h; exact one_lt_inv₀ (zero_lt_iff.2 h0) |>.2 h
    · intro h; exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h

theorem cst_le (V : HPlace Ω F) (c : Ω) : V.1.valuation (algebraMap Ω F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem val_const (V : HPlace Ω F) (c : Ω) : Val V (algebraMap Ω F c) c := by
  show V.1.valuation _ < 1
  simp

theorem val_le (V : HPlace Ω F) {x : F} {c : Ω} (h : Val V x c) : V.1.valuation x ≤ 1 := by
  have : x = (x - algebraMap Ω F c) + algebraMap Ω F c := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h.le (cst_le V c))

theorem val_add (V : HPlace Ω F) {x y : F} {c e : Ω} (hx : Val V x c) (hy : Val V y e) : Val V (x + y) (c + e) := by
  show V.1.valuation _ < 1
  have : x + y - algebraMap Ω F (c + e) = (x - algebraMap Ω F c) + (y - algebraMap Ω F e) := by
    rw [map_add]; ring
  rw [this]
  exact Valuation.map_add_lt _ hx hy

theorem val_mul (V : HPlace Ω F) {x y : F} {c e : Ω} (hx : Val V x c) (hy : Val V y e) : Val V (x * y) (c * e) := by
  show V.1.valuation _ < 1
  have : x * y - algebraMap Ω F (c * e) = x * (y - algebraMap Ω F e) + algebraMap Ω F e * (x - algebraMap Ω F c) := by
    rw [map_mul]; ring
  rw [this]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le V hx)) hy
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (cst_le V e)) hx

theorem val_inv (V : HPlace Ω F) {x : F} {c : Ω} (hx : Val V x c) (hc : c ≠ 0) : Val V x⁻¹ c⁻¹ := by
  show V.1.valuation _ < 1
  have h1 : V.1.valuation x = 1 := PadicSections.G.LocalCurveModels.Q.DeL.valuation_eq_one_of_value_ne_zero₂ V hx hc
  have hx0 : x ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  have hc0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  have : x⁻¹ - algebraMap Ω F c⁻¹ = -(x - algebraMap Ω F c) * x⁻¹ * (algebraMap Ω F c)⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rw [this, map_mul, map_mul, Valuation.map_neg, map_inv₀, map_inv₀, h1, PadicSections.G.LocalCurveModels.Q.DeL.place_valuation_algebraMap V hc]
  simp only [inv_one, mul_one]; exact hx

theorem val_inv_of_not_mem (V : HPlace Ω F) {x : F} (hx : x ∉ V.1) : Val V x⁻¹ 0 := by
  show V.1.valuation _ < 1
  rw [map_zero, sub_zero, valuation_lt_one_iff_eq_zero_or_inv_notMem₂₇]
  right; rwa [inv_inv]

theorem val_push (s : ConstantPreservingAut₃ Ω F) (V : HPlace Ω F) {x : F} {c c' : Ω} (hx : s.σ x = x)
    (hc : s.σ (algebraMap Ω F c) = algebraMap Ω F c') (h : Val V x c) : Val (HPlace.push s V) x c' := by
  have hxs : s.σ.symm x = x := by rw [RingEquiv.symm_apply_eq]; exact hx.symm
  have hcs : s.σ.symm (algebraMap Ω F c') = algebraMap Ω F c := by rw [RingEquiv.symm_apply_eq]; exact hc.symm
  have h' := (valuation_lt_one_iff_eq_zero_or_inv_notMem₂₇ V.1 _).1 h
  show (HPlace.push s V).1.valuation _ < 1
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₇]
  rcases h' with h0 | hn
  · left
    have : x - algebraMap Ω F c' = s.σ (x - algebraMap Ω F c) := by rw [map_sub, hx, hc]
    rw [this, h0, map_zero]
  · right
    intro hm
    apply hn
    have := (ValuationSubring.mem_comap).1 hm
    simpa [map_inv₀, map_sub, hxs, hcs] using this

end V
end PadicSections.G.UltrafilterValuesUnderAction
