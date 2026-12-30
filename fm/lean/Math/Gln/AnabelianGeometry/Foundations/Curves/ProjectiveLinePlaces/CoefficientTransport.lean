import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlacesOverPoints

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace RatFuncPlaceTransport

open B Polynomial

variable {k : Type} [Field k]

def tT (θ : k ≃+* k) : RatFunc k ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv θ)

theorem tT_C (θ : k ≃+* k) (c : k) : tT θ (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (θ c) := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C]
  unfold tT
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem tT_X (θ : k ≃+* k) : tT θ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X]
  unfold tT
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem tT_symm_C (θ : k ≃+* k) (c : k) :
    (tT θ).symm (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (θ.symm c) := by
  rw [RingEquiv.symm_apply_eq, tT_C]; simp

theorem tT_symm_X (θ : k ≃+* k) : (tT θ).symm RatFunc.X = RatFunc.X := by
  rw [RingEquiv.symm_apply_eq, tT_X]

theorem val_lt_iff {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases h0 : x = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    have hv : A.valuation x ≠ 0 := by simpa using h0
    rw [not_le, one_lt_inv₀ (zero_lt_iff.2 hv)]

theorem comap_lt {L : Type} [Field L] (A : ValuationSubring L) (τ : L ≃+* L) (x : L) :
    (A.comap τ.toRingHom).valuation x < 1 ↔ A.valuation (τ x) < 1 := by
  rw [val_lt_iff, val_lt_iff, ValuationSubring.mem_comap]
  simp [map_inv₀]

theorem comap_gt {L : Type} [Field L] (A : ValuationSubring L) (τ : L ≃+* L) (x : L) :
    1 < (A.comap τ.toRingHom).valuation x ↔ 1 < A.valuation (τ x) := by
  rw [← not_le, ← not_le, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]
  rfl

def tPl (θ : k ≃+* k) (V : HPlace k (RatFunc k)) : HPlace k (RatFunc k) :=
  ⟨V.1.comap (tT θ).symm.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      change (tT θ).symm (algebraMap k (RatFunc k) c) ∈ V.1
      rw [tT_symm_C]; exact V.2.1 _,
    fun h => V.2.2 (eq_top_iff.2 fun y _ => by
      have : tT θ y ∈ V.1.comap (tT θ).symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this)⟩

theorem tPl_val (θ : k ≃+* k) (V : HPlace k (RatFunc k)) : (tPl θ V).1 = V.1.comap (tT θ).symm.toRingHom := rfl

theorem tPl_over (θ : k ≃+* k) {V : HPlace k (RatFunc k)} {x : Option k} (h : OverPt x V) :
    OverPt (x.map θ) (tPl θ V) := by
  cases x with
  | none =>
    change 1 < (V.1.comap (tT θ).symm.toRingHom).valuation RatFunc.X
    rw [comap_gt, tT_symm_X]; exact h
  | some c =>
    change (V.1.comap (tT θ).symm.toRingHom).valuation (RatFunc.X - algebraMap k (RatFunc k) (θ c)) < 1
    rw [comap_lt, map_sub, tT_symm_X, tT_symm_C, RingEquiv.symm_apply_apply]; exact h

end RatFuncPlaceTransport
end HR
end G
end PadicSections
