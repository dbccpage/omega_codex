import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformInfinitePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassWeakParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.Proofs₂.RealCapelliEigenvalues

theorem main : AdelicAnalysis.St_cmp → ArchimedeanModels.CapelliEigenvalueViaKernels → ArchimedeanModels.CapelliCommutesWithRightTranslation → St_Ewk := by
  intro _ hil hK k _ _ 𝕜 _ _ _ μ ι _ A n i l hh
  obtain ⟨𝓕, hKM, hiff⟩ := hil 𝕜 μ n l hh
  refine ⟨𝓕, hKM, ?_, ?_⟩
  · intro w₀ hI₀ F hF g' g
    obtain ⟨y, h, rfl, hc⟩ := split A i g'
    set W : GL (Fin n) 𝕜 → ℂ := fun z => w₀ (g * h * jA A i z) with hW
    have hWs : MatrixDerivatives.Sm W := sm_of_smoothAt_jA A i hI₀.2.1 (g * h)
    have e0 : ∀ x, w₀ (g * jA A i x * (h * jA A i y)) = W (x * y) := fun x => by
      simp only [hW, map_mul]
      congr 1
      rw [mul_assoc g, ← mul_assoc (jA A i x), ← hc x]; simp only [mul_assoc]
    have e1 : ∀ u z, capelli (MonoidHom.id _) u W z = (l.map (u + ·)).prod * W z := fun u z => by
      rw [← cap_loc (jA A i) u w₀ (g * h) z, hI₀.2.2 u]
    have e2 := (hiff (fun x => W (x * y)) (smoothGL_mul_right hWs y)).1 (fun u x => by rw [hK 𝕜 n W u x y hWs, e1]) F hF 1
    simp only [ArchimedeanModels.cJ, e0]
    simpa [ArchimedeanModels.Rb] using e2
  · intro v hc hs B1
    refine ⟨hc, hs, fun u g => ?_⟩
    have hsg : MatrixDerivatives.Sm fun z => v (g * jA A i z) := sm_of_smoothAt_jA A i hs g
    have C1 := (hiff _ hsg).2 (fun F hF g₂ => by
      have h1 := B1 F hF (g * jA A i g₂)
      simp only [ArchimedeanModels.cJ] at h1
      simp only [ArchimedeanModels.Rb, MonoidHom.id_apply, map_mul, ← mul_assoc]
      exact h1) u 1
    rw [← cap_loc (jA A i) u v g 1] at C1
    simpa using C1

end GeneralLinearForms.Proofs₂.MaassWeakParameters
