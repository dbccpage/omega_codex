import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.Decay
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.EntireFunctions.AffineSubstitution

open Matrix MeasureTheory
open scoped Classical SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma tri_add (c c' : Tri n → 𝕜) : tri (c + c') = tri c + tri c' := by
  ext a b; simp only [tri, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

lemma tri_smul (r : ℝ) (c : Tri n → 𝕜) : tri (r • c) = r • tri c := by
  ext a b; simp only [tri, of_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp

def LL (x : GL (Fin n) 𝕜) : (Tri n → 𝕜) →ₗ[ℝ] Mx n 𝕜 where
  toFun c := of.symm (tri c * x.val)
  map_add' c c' := by rw [tri_add, Matrix.add_mul]; rfl
  map_smul' r c := by rw [tri_smul, Matrix.smul_mul]; rfl

lemma ker_LL_eq_bot (x : GL (Fin n) 𝕜) : LinearMap.ker (LL x) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro c hc
  have h1 : tri c * x.val = 0 := hc
  have h2 : tri c = 0 := by
    have := congrArg (· * x.inv) h1
    simpa [Matrix.mul_assoc, x.val_inv] using this
  funext p
  have := congrFun (congrFun h2 p.1.1) p.1.2
  simpa [tri, p.2] using this

lemma integ [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x : GL (Fin n) 𝕜) (J : Matrix (Fin n) (Fin n) 𝕜) :
    Integrable (fun c : Tri n → 𝕜 => Ψ (of.symm ((tri c + J) * x.val))) (Measure.pi fun _ => μ) := by
  haveI : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  haveI : FiniteDimensional ℝ (Tri n → 𝕜) := inferInstance
  haveI : BorelSpace (Tri n → 𝕜) := inferInstance
  haveI : (Measure.pi fun _ : Tri n => μ).IsAddHaarMeasure := inferInstance
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (LL x) (ker_LL_eq_bot x)
  set g : (Tri n → 𝕜) → Mx n 𝕜 := fun c => (LL x).toContinuousLinearMap c + of.symm (J * x.val) with hg
  have h1 : g.HasTemperateGrowth := (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)
  have h2 : AntilipschitzWith K g := fun a b => by
    simp only [hg, edist_add_right]
    exact hK a b
  have := (SchwartzMap.compCLMOfAntilipschitz ℂ h1 h2 Ψ).integrable (μ := Measure.pi fun _ => μ)
  refine this.congr (Filter.Eventually.of_forall fun c => ?_)
  rw [SchwartzMap.compCLMOfAntilipschitz_apply]
  simp only [Function.comp, hg]
  congr 1
  rw [Matrix.add_mul]; rfl

end GeneralLinearForms.Proofs₂.PartialFourierTriangularIntegral
