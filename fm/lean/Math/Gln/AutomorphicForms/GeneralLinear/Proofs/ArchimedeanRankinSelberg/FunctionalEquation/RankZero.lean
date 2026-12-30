import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationRankZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

instance instSubsingletonGeneralLinearGroupFinOfNatNat : Subsingleton (GL (Fin 0) 𝕜) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

theorem dt1 (x : GL (Fin 0) 𝕜) : dt x = 1 := by
  apply Units.ext
  simp [dt, Matrix.GeneralLinearGroup.det]

theorem md1 : md (1 : 𝕜) = 1 := by simp [md]

theorem fm0 [MeasurableSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ] (Ψ : Mx 0 𝕜 → ℂ) (y : Mx 0 𝕜) : MatrixFourierTransform₂ μ Ψ y = Ψ y := by
  have hd : muM μ 0 0 = Measure.dirac default := by
    unfold muM
    exact Measure.pi_of_empty _ _
  unfold MatrixFourierTransform₂
  rw [hd, integral_dirac]
  have : (of (default : Mx 0 𝕜) * of y).trace = 0 := by simp [Matrix.trace]
  rw [this, Subsingleton.elim (default : Mx 0 𝕜) y]
  simp [ek]

theorem main : RankZeroWeakEquation := by
  intro 𝕜 _ _ _ μ hμ f
  have := hμ.1
  refine ⟨⟨0, fun g => ⟨continuous_of_const fun x y => by rw [Subsingleton.elim x y], ‖f 1‖, fun x C _ _ => ?_⟩⟩, fun i k₀ _ a Ψ g => ?_⟩
  · rw [Subsingleton.elim (g * (MonoidHom.id _) x) 1]; simp
  · congr 1
    funext x
    have h : MatrixFourierTransform₂ μ (⇑Ψ) x.val = Ψ x.val := fm0 μ _ _
    rw [h, dt1, Subsingleton.elim x⁻¹ x]
    simp [leftListKernel, rightListKernel, md1]

end GeneralLinearForms.Proofs₂.FunctionalEquationRankZero
