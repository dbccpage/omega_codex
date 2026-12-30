import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants

noncomputable section

namespace PadicSections
namespace G
namespace SplitPlaceFixedPolynomial

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

theorem lt_one_iff (W : ValuationSubring (RatFuncZModClosure p)) (x : RatFuncZModClosure p) :
    W.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ W := by
  by_cases h0 : x = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [← W.valuation_le_one_iff, map_inv₀, not_le]
    have h3 : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    exact (one_lt_inv_iff₀.trans (and_iff_right (zero_lt_iff.mpr h3))).symm

theorem keeps_lt (W : ValuationSubring (RatFuncZModClosure p)) (c : RatFuncZModGaloisGroup p) (hc : CKeeps c W) (x : RatFuncZModClosure p) :
    W.valuation (c x) < 1 ↔ W.valuation x < 1 := by
  rw [lt_one_iff, lt_one_iff, ← map_inv₀, hc, map_eq_zero_iff _ c.injective]

theorem aut_apply_cX₂ (c : RatFuncZModGaloisGroup p) : c (cX p) = cX p := c.commutes _

theorem fix_alpha (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
    (hα : W.valuation (cX p - α) < 1) (c : RatFuncZModGaloisGroup p) (hc : CKeeps c W) : c α = α := by
  have h1 : W.valuation (cX p - c α) < 1 := by
    rw [← aut_apply_cX₂ p c, ← map_sub, keeps_lt p W c hc]; exact hα
  have hck : c α ∈ kF p := by
    obtain ⟨n, hn, h⟩ := hαk
    exact ⟨n, hn, by rw [← map_pow, h]⟩
  exact (residue_unique p W hαk hck hα h1).symm

theorem fix_poly (c : RatFuncZModGaloisGroup p) (α : RatFuncZModClosure p) (g : Polynomial (ZMod p)) :
    c (aeval α g) = aeval (c α) g := by
  have := Polynomial.aeval_algHom_apply
    (((c : RatFuncZModClosure p ≃ₐ[RatFunc (ZMod p)] RatFuncZModClosure p) : RatFuncZModClosure p →ₐ[RatFunc (ZMod p)] RatFuncZModClosure p).restrictScalars (ZMod p)) α g
  exact this.symm

theorem close (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
    (hα : W.valuation (cX p - α) < 1) (c : RatFuncZModGaloisGroup p) (hc : CKeeps c W) (θ : RatFuncZModClosure p)
    (g : Polynomial (ZMod p)) (ht : W.valuation (θ - aeval α g) < 1) :
    W.valuation (c θ - θ) < 1 := by
  have hct : c (aeval α g) = aeval α g := by rw [fix_poly, fix_alpha p W hαk hα c hc]
  have h1 : W.valuation (c θ - aeval α g) < 1 := by
    rw [← hct, ← map_sub, keeps_lt p W c hc]; exact ht
  have : c θ - θ = (c θ - aeval α g) - (θ - aeval α g) := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 ht)

end SplitPlaceFixedPolynomial
end G
end PadicSections
