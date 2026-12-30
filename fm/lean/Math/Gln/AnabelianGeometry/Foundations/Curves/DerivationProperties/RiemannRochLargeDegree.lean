import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

open Classical

namespace PadicSections.G
namespace LargeDegreeRiemannRoch

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem riemann_roch_of_large_degree {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hM : C.IsCurveModel) (D : C.Dv)
    (hD : 2 * (C.g : ℤ) - 1 ≤ B.HDiv.deg D) : (C.ℓ D : ℤ) = B.HDiv.deg D + 1 - C.g := by
  haveI := hU.2.2.1
  obtain ⟨Kc, hK⟩ := PadicSections.K.riemannRoch_by_repartitions Ω C.F hM.1 C.g hM.2.1
  have h0 := hK 0
  have h1 := hK Kc
  have hr0 : Module.finrank Ω (B.LSp (0 : C.Dv)) = 1 := PadicSections.G.PrincipalDivisorDegreeZero₃.finrank_riemannRochSpace_zero₃ hM.1
  rw [sub_zero] at h0
  rw [sub_self] at h1
  have hdeg0 : B.HDiv.deg (0 : C.Dv) = 0 := by simp [B.HDiv.deg]
  rw [hdeg0, hr0] at h0
  rw [hr0] at h1
  have hdK : B.HDiv.deg Kc = 2 * (C.g : ℤ) - 2 := by omega
  have h2 := hK D
  have hbot : B.LSp (Kc - D) = ⊥ := PadicSections.G.PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hM.1 _ (by rw [PadicSections.V.CPMove_deg_sub]; omega)
  rw [hbot, finrank_bot] at h2
  unfold Cv.ℓ
  omega

end LargeDegreeRiemannRoch
end PadicSections.G
