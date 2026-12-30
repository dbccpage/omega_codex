import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.ZeroGroup
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem denominator_add_lattice_eq_zero_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {p : ℕ} {k : Type}
    [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ} (hT : T.IsThetaVariety p k h)
    {n : ℕ} (B : Fin n → T.M) (X l : T.M) (hl : l ∈ T.Λ) :
    T.ThetaTranslateProduct B (X + l) = 0 ↔ T.ThetaTranslateProduct B X = 0 := by
  unfold ThetaVarietyData.ThetaTranslateProduct
  rw [Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have e : X + l + B i = (X + B i) + ((⟨l, hl⟩ : T.Λ) : T.M) := by simp only; abel
  rw [e, hT.o1 (X + B i) ⟨l, hl⟩]
  have h1 : ((T.c ⟨l, hl⟩ : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
  have h2 : T.χv ⟨l, hl⟩ (X + B i) ≠ 0 := Units.ne_zero _
  constructor
  · intro h0
    rcases mul_eq_zero.1 h0 with h3 | h3
    · exact absurd h3 (mul_ne_zero h1 h2)
    · exact h3
  · intro h0; rw [h0, mul_zero]

theorem placeValue_map_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂) :
    C.vl V 0 = 0 := by
  have hex : ∃ a : Ω, V.1.valuation (0 - algebraMap Ω C.F a) < 1 :=
    ⟨0, by rw [map_zero, sub_zero, map_zero]; exact zero_lt_one⟩
  unfold Cv.vl
  rw [dif_pos hex]
  by_contra ha
  have hs := Classical.choose_spec hex
  set a := Classical.choose hex
  have hm : algebraMap Ω C.F a ∈ V.1 := V.2.1 a
  have hm' : algebraMap Ω C.F a⁻¹ ∈ V.1 := V.2.1 a⁻¹
  have hu : V.1.valuation (algebraMap Ω C.F a) = 1 := by
    apply le_antisymm ((V.1.valuation_le_one_iff _).2 hm)
    have h1 := (V.1.valuation_le_one_iff _).2 hm'
    rw [map_inv₀, map_inv₀] at h1
    have hne : V.1.valuation (algebraMap Ω C.F a) ≠ 0 := by
      rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap Ω C.F).injective]; exact ha
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h1
  rw [zero_sub, Valuation.map_neg, hu] at hs
  exact lt_irrefl _ hs

end PadicSections.G.Mv
