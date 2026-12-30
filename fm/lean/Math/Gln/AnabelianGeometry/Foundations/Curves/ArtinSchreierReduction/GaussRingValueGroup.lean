import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GaussRing

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K] {w : ValuationSubring K} {Y : Type} [Field Y] [Algebra K Y]
  {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
  {p : ℕ} {Φ : Polynomial (Polynomial w)} {z y : Y} {z₀ y₀ : Y₀}

theorem isUnit_gaussGenericEval_div (H : IsGaussReductionData w p Φ z y z₀ y₀) {P Q : Polynomial (Polynomial w)}
    (hP : GaussSpecialEval w z₀ y₀ P ≠ 0) (hQ : GaussSpecialEval w z₀ y₀ Q ≠ 0) :
    IsUnit (⟨_, (⟨P, Q, hQ, rfl⟩ : GaussGenericEval w z y P / GaussGenericEval w z y Q ∈
      CurveGaussRing H)⟩ : CurveGaussRing H) := by
  have hinv : (GaussGenericEval w z y P / GaussGenericEval w z y Q)⁻¹ ∈ CurveGaussRing H :=
    ⟨Q, P, hP, by rw [inv_div]⟩
  refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext ?_)
  change (GaussGenericEval w z y P / GaussGenericEval w z y Q) *
    (GaussGenericEval w z y P / GaussGenericEval w z y Q)⁻¹ = 1
  exact mul_inv_cancel₀ (div_ne_zero (gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hP) (gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hQ))

theorem algebraMap_mem_curveGaussRing_iff (H : IsGaussReductionData w p Φ z y z₀ y₀) (c : K) :
    algebraMap K Y c ∈ CurveGaussRing H ↔ c ∈ w := by
  refine ⟨fun h => ?_, fun h => algebraMap_mem_curveGaussRing H h⟩
  obtain ⟨P, Q, hQ, hc⟩ := h
  by_contra hcw
  have hc0 : c ≠ 0 := fun h0 => hcw (h0 ▸ w.zero_mem)
  have hci : c⁻¹ ∈ w := (w.mem_or_inv_mem c).resolve_left hcw
  have hres : IsLocalRing.residue w ⟨c⁻¹, hci⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    change w.valuation c⁻¹ < 1
    rw [map_inv₀]
    apply inv_lt_one_of_one_lt₀
    rw [← not_le, w.valuation_le_one_iff]
    exact hcw
  have hQne := gaussGenericEval_ne_zero_of_gaussSpecialEval_ne_zero H hQ
  have hPc : GaussGenericEval w z y P = algebraMap K Y c * GaussGenericEval w z y Q := by
    rw [hc, div_mul_cancel₀ _ hQne]
  have hQc : GaussGenericEval w z y (Q - C (C ⟨c⁻¹, hci⟩) * P) = 0 := by
    rw [map_sub, gaussGenericEval_C_mul, hPc]
    change _ - algebraMap K Y c⁻¹ * _ = _
    rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero (algebraMap K Y)).2 hc0), one_mul, sub_self]
  have h0 := gaussSpecialEval_eq_zero_of_gaussGenericEval_eq_zero H _ hQc
  rw [map_sub, map_mul, bivariateEval_CC] at h0
  apply hQ
  rw [sub_eq_zero] at h0
  rw [h0]
  simp [hres]

theorem gaussRingResidueHom_surjective (H : IsGaussReductionData w p Φ z y z₀ y₀) :
    Function.Surjective (GaussRingResidueHom H) := by
  intro b
  obtain ⟨P₀, Q₀, hQ₀, rfl⟩ := exists_eq_bivariateEval_div H.2.2.2.2.2.2.2.2.2.2 b
  have hs : Function.Surjective (Polynomial.map (Polynomial.mapRingHom (IsLocalRing.residue w))) :=
    Polynomial.map_surjective _ (Polynomial.map_surjective _ IsLocalRing.residue_surjective)
  obtain ⟨P, rfl⟩ := hs P₀
  obtain ⟨Q, rfl⟩ := hs Q₀
  rw [bivariateEval_map] at hQ₀ ⊢
  rw [bivariateEval_map]
  exact ⟨⟨_, ⟨P, Q, hQ₀, rfl⟩⟩, gaussRingResidueHom_eq H _ hQ₀ rfl⟩

theorem gaussRingResidueHom_eq_zero_iff (H : IsGaussReductionData w p Φ z y z₀ y₀) (a : CurveGaussRing H) :
    GaussRingResidueHom H a = 0 ↔ (CurveGaussRing H).valuation (a : Y) < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hu
    have := hu.map (GaussRingResidueHom H)
    rw [h] at this
    exact not_isUnit_zero this
  · intro hnu
    by_contra h
    obtain ⟨P, Q, hQ, ha⟩ := (mem_curveGaussRing_iff H).1 a.2
    rw [gaussRingResidueHom_eq H a hQ ha] at h
    have hP : GaussSpecialEval w z₀ y₀ P ≠ 0 := fun h0 => h (by rw [h0, zero_div])
    apply hnu
    have e : a = ⟨_, (⟨P, Q, hQ, rfl⟩ : GaussGenericEval w z y P / GaussGenericEval w z y Q ∈
      CurveGaussRing H)⟩ := Subtype.ext ha
    rw [e]
    exact isUnit_gaussGenericEval_div H hP hQ

theorem exists_curveGaussRing_valuation_eq_const (H : IsGaussReductionData w p Φ z y z₀ y₀) (a : Y) :
    ∃ c : K, (CurveGaussRing H).valuation a = (CurveGaussRing H).valuation (algebraMap K Y c) := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨c, P, Q, -, hP, hQ, rfl⟩ := exists_eq_const_mul_gaussGenericEval_div H ha
  refine ⟨c, ?_⟩
  have h1 := (ValuationSubring.valuation_eq_one_iff _ _).1 (isUnit_gaussGenericEval_div H hP hQ)
  rw [map_mul]
  rw [show (CurveGaussRing H).valuation (GaussGenericEval w z y P / GaussGenericEval w z y Q) = 1
    from h1, mul_one]

end G
end PadicSections
