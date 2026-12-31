import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ComplexPlaces.NonzeroSmoothVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorInfinitesimalCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.GammaFactorGrowth GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂ GeneralLinearForms.Proofs₂.InfinitesimalCharacterUniqueness

theorem main : ArchimedeanParameters.St_lvl → ArchimedeanModels.ClassInfinitesimalCharacterUnique → ArchimedeanModels.CapelliEigenvalueViaKernels → ArchimedeanModels.CapelliCommutesWithRightTranslation → ArchimedeanModels.KernelAnnihilationTransfer → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanParameters.St_cs → ArchimedeanParameters.WhittakerAtOneNonvanishing → EigenformVectorInfinitesimalCharacter := by
  intro _ hcap hil hK htrf hmod hcs hnz k _ _ _ _ 𝕜 _ _ _ μ ι _ A f i hμ hE v hCl hs
  have hh : μ.IsAddHaarMeasure := hμ.1
  obtain ⟨v₀, g₀, hCl₀, hSmA, _⟩ := NonzeroSmoothVector.vec hmod hcs hnz k 𝕜 ι A μ f hμ hE
  obtain ⟨p, p', hp⟩ := hcap k 𝕜 μ ι A f hμ
  set w₀ : G k f.n → ℂ := ⇑v₀ with hw₀
  have hI₀ := (hp w₀ hCl₀ hSmA i).1
  obtain ⟨𝓕, hKM, hiff⟩ := hil 𝕜 μ f.n (p i) hh
  have A1 : ∀ F ∈ 𝓕, ∀ g' g, ArchimedeanModels.cJ μ A i F (fun y => w₀ (y * g')) g = 0 := by
    intro F hF g' g
    obtain ⟨y, h, rfl, hc⟩ := split A i g'
    set W : GL (Fin f.n) 𝕜 → ℂ := fun z => w₀ (g * h * jA A i z) with hW
    have hWs : Sm W := sm_of_smoothAt_jA A i hI₀.2.1 (g * h)
    have e0 : ∀ x, w₀ (g * jA A i x * (h * jA A i y)) = W (x * y) := fun x => by
      simp only [hW, map_mul]
      congr 1
      rw [mul_assoc g, ← mul_assoc (jA A i x), ← hc x]; simp only [mul_assoc]
    have e1 : ∀ u z, capelli (MonoidHom.id _) u W z = ((p i).map (u + ·)).prod * W z := fun u z => by
      rw [← cap_loc (jA A i) u w₀ (g * h) z, hI₀.2.2 u]
    have e2 := (hiff (fun x => W (x * y)) (smoothGL_mul_right hWs y)).1 (fun u x => by rw [hK 𝕜 f.n W u x y hWs, e1]) F hF 1
    simp only [ArchimedeanModels.cJ, e0]
    simpa [ArchimedeanModels.Rb] using e2
  have B1 : ∀ F ∈ 𝓕, ∀ g, ArchimedeanModels.cJ μ A i F v g = 0 := fun F hF g =>
    htrf k 𝕜 μ ι A f hh i F w₀ (hKM F hF).1 hCl₀ (A1 F hF) v hCl g
  refine ⟨p i, hI₀.1, hs, fun u g => ?_⟩
  have hsg : Sm fun z => v (g * jA A i z) := sm_of_smoothAt_jA A i hs g
  have C1 := (hiff _ hsg).2 (fun F hF g₂ => by
    have h1 := B1 F hF (g * jA A i g₂)
    simp only [ArchimedeanModels.cJ] at h1
    simp only [ArchimedeanModels.Rb, MonoidHom.id_apply, map_mul, ← mul_assoc]
    exact h1) u 1
  rw [← cap_loc (jA A i) u v g 1] at C1
  simpa using C1

end GeneralLinearForms.Proofs₂.SmoothVectorInfinitesimalCharacter
