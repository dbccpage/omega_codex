import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.AlgebraicExtension
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G

theorem exists_valuationSubring_over_rational_point (F : Type) [Field F] [Fintype F] (t₀ : F) :
    ∃ w : ValuationSubring (RatFuncClosure F), w ≠ ⊤ ∧
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (RatFuncClosure F) t₀) < 1 := by
  let u := RatFuncLinearPrimes.ue t₀
  let V0 := (u.valuation (RatFunc F)).valuationSubring
  obtain ⟨w, hw⟩ := exists_valuationSubring_comap_eq₆ (algebraMap (RatFunc F) (RatFuncClosure F)) V0
  set y : RatFunc F := RatFunc.X - RatFunc.C t₀ with hy
  have hy0 : y ≠ 0 := RatFuncLinearPrimes.lin_ne_zero t₀
  have hkey : HE.ratFuncVariableInClosure (F := F) - algebraMap F (RatFuncClosure F) t₀ = algebraMap (RatFunc F) (RatFuncClosure F) y := by
    rw [hy, map_sub, HE.ratFuncVariableInClosure, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  have hv : u.valuation (RatFunc F) y < 1 := by
    have h := RatFuncLinearPrimes.wv_ue_X_sub_C_self t₀
    change u.valuation (RatFunc F) y = _ at h
    rw [h]
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hnot : (algebraMap (RatFunc F) (RatFuncClosure F) y)⁻¹ ∉ w := by
    intro h
    rw [← map_inv₀] at h
    have h2 : y⁻¹ ∈ V0 := by
      rw [← hw]; exact h
    have h3 : u.valuation (RatFunc F) y⁻¹ ≤ 1 := h2
    have h4 := ((u.valuation (RatFunc F)).one_lt_val_iff (inv_ne_zero hy0)).mpr (by rw [inv_inv]; exact hv)
    exact absurd h3 (not_le.mpr h4)
  refine ⟨w, fun h => hnot (h ▸ ValuationSubring.mem_top _), ?_⟩
  rw [hkey]
  exact (valuation_lt_one_iff_eq_zero_or_inv_notMem₁₅ w _).mpr (Or.inr hnot)

end G
end PadicSections
