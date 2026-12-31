import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.PlacesAndPrimes.Localization

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open NumberField

theorem valuation_galois_lt_one_iff (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) (hg : ∀ a, g a ∈ u ↔ a ∈ u)
    (c : HE.Cl ℚ) : u.valuation (g c) < 1 ↔ u.valuation c < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, hg]
  simp

theorem mem_act_iff_inv_apply_mem₂ (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) (a : HE.Cl ℚ) :
    a ∈ HE.act g u ↔ g⁻¹ a ∈ u := by
  show g.symm a ∈ u ↔ _
  rw [AlgEquiv.aut_inv]

theorem valuation_act_lt_one_iff_rat (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) (a : HE.Cl ℚ) :
    (HE.act g u).valuation a < 1 ↔ u.valuation (g⁻¹ a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    mem_act_iff_inv_apply_mem₂, map_inv₀]
  simp

theorem act_ne_top_of_ne_top (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) (hu : u ≠ ⊤) :
    HE.act g u ≠ ⊤ := by
  intro h
  apply hu
  refine eq_top_iff.mpr fun b _ => ?_
  have : g b ∈ HE.act g u := by rw [h]; exact ValuationSubring.mem_top _
  rw [mem_act_iff_inv_apply_mem₂] at this
  simpa using this

theorem apply_coe_Fx_of_mem (W : Subgroup (HE.GK ℚ)) {g : HE.GK ℚ} (hg : g ∈ W) (x : Fx W) :
    g (x : HE.Cl ℚ) = x :=
  (IntermediateField.mem_fixedField_iff W _).mp x.2 g hg

theorem pu_act_eq_of_mem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] {g : HE.GK ℚ} (hg : g ∈ W)
    (u : ValuationSubring (HE.Cl ℚ)) : pu W (HE.act g u) = pu W u := by
  ext x
  rw [mem_pu_iff_valuation_lt_one, mem_pu_iff_valuation_lt_one, valuation_act_lt_one_iff_rat, apply_coe_Fx_of_mem W (W.inv_mem hg)]

theorem isFrobenius_conj₂ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] {g σ : HE.GK ℚ} (hσ : σ ∈ W)
    {u : ValuationSubring (HE.Cl ℚ)} (h : IsFrobeniusAtValuationSubring W g u) : IsFrobeniusAtValuationSubring W (σ * g * σ⁻¹) (HE.act σ u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨act_ne_top_of_ne_top σ u h1, ?_, ?_⟩
  · intro a
    rw [mem_act_iff_inv_apply_mem₂, mem_act_iff_inv_apply_mem₂]
    simp only [AlgEquiv.mul_apply]
    rw [show σ⁻¹ (σ (g (σ⁻¹ a))) = g (σ⁻¹ a) by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl, h2]
  · intro a ha
    rw [mem_act_iff_inv_apply_mem₂] at ha
    rw [valuation_act_lt_one_iff_rat, pu_act_eq_of_mem W hσ]
    simp only [AlgEquiv.mul_apply, map_sub, map_pow]
    rw [show σ⁻¹ (σ (g (σ⁻¹ a))) = g (σ⁻¹ a) by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl]
    exact h3 _ ha

theorem inertAt_inv_mul_of_Fb (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] {g g' : HE.GK ℚ}
    {u : ValuationSubring (HE.Cl ℚ)} (h : IsFrobeniusAtValuationSubring W g u) (h' : IsFrobeniusAtValuationSubring W g' u) : HE.InertAt (g⁻¹ * g') u := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨-, h2', h3'⟩ := h'
  have hinv : ∀ a, g⁻¹ a ∈ u ↔ a ∈ u := by
    intro a
    rw [← h2]
    rw [show g (g⁻¹ a) = a by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl]
  refine ⟨?_, ?_⟩
  · intro a
    simp only [AlgEquiv.mul_apply]
    rw [hinv, h2']
  · intro a ha
    simp only [AlgEquiv.mul_apply]
    rw [← valuation_galois_lt_one_iff g u h2]
    rw [map_sub, show g (g⁻¹ (g' a)) = g' a by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl]
    have e : g' a - g a = (g' a - a ^ Ideal.absNorm (pu W u)) - (g a - a ^ Ideal.absNorm (pu W u)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h3' a ha) (h3 a ha))

end RealQuadraticModularity
end G
end PadicSections
