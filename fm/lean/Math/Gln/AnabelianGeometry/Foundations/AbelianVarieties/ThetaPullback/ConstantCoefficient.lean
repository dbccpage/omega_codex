import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem cf_zero_zero_algebraMap {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (V : C.CurvePlace₂) (u : Ω) : C.cf V 0 0 (algebraMap Ω C.F u) = u := by
  have hex : C.IsExp V 0 (algebraMap Ω C.F u) (fun i => if i = 0 then u else 0) :=
    Cv.isExp_algebraMap V 0 u
  unfold Cv.cf
  rw [dif_pos ⟨_, hex⟩]
  set a := Classical.choose (⟨_, hex⟩ : ∃ a, C.IsExp V 0 (algebraMap Ω C.F u) a) with ha
  have hs := Classical.choose_spec (⟨_, hex⟩ : ∃ a, C.IsExp V 0 (algebraMap Ω C.F u) a)
  rw [← ha] at hs
  obtain ⟨M, hM, hN⟩ := hs
  have h0 := hN 0
  rw [map_zero] at h0
  simp only [Nat.cast_zero, zero_add, zpow_one] at h0
  rw [le_zero_iff, map_eq_zero, sub_eq_zero] at h0
  have hsum : (∑ i ∈ Finset.Icc (-(0 : ℤ)) M, algebraMap Ω C.F (a i) * (0 : C.F) ^ (-i)) =
      if 0 ≤ M then algebraMap Ω C.F (a 0) else 0 := by
    split_ifs with hM0
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro i _ hi
        rw [zero_zpow _ (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_Icc.2 ⟨by simp, hM0⟩) h
    · apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_Icc] at hi
      omega
  rw [hsum] at h0
  split_ifs at h0 with hM0
  · exact ((algebraMap Ω C.F).injective h0).symm
  · have : a 0 = 0 := hM 0 (by omega)
    rw [this]
    exact (algebraMap Ω C.F).injective (by rw [h0, map_zero])

theorem cf_un_zero_algebraMap (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) (u : Ω) :
    C.cf V (un C V) 0 (algebraMap Ω C.F u) = u := by
  by_cases h : ∃ τ : C.F, B.IsUnif V τ
  · have hτ : B.IsUnif V (un C V) := by
      unfold un; rw [dif_pos h]; exact Classical.choose_spec h
    have hu := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) hτ).1 (algebraMap Ω C.F u)
    rw [ExpansionUnderAutomorphism.laurentCoeff_eq_of_isExp₂ C hu (Cv.isExp_algebraMap V _ u)]
    simp
  · have : un C V = 0 := by unfold un; rw [dif_neg h]
    rw [this]
    exact cf_zero_zero_algebraMap C V u

end PadicSections.G.Mv
