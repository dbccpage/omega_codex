import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GroupIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

abbrev RowVectorSpace (𝕜 : Type) (m : ℕ) : Type := Fin (m + 1) → 𝕜
abbrev Fr (𝕜 : Type) (m : ℕ) : Type := Fin m → Fin (m + 1) → 𝕜

def eC : (RowVectorSpace 𝕜 m × Fr 𝕜 m) ≃L[ℝ] Mx (m + 1) 𝕜 :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (m + 1) => Fin (m + 1) → 𝕜)).toContinuousLinearEquiv
def RowSplitSchwartzMap (Ψ : 𝓢(Mx (m + 1) 𝕜, ℂ)) : 𝓢(RowVectorSpace 𝕜 m × Fr 𝕜 m, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eC Ψ
theorem Pt_apply (Ψ : 𝓢(Mx (m + 1) 𝕜, ℂ)) (p : RowVectorSpace 𝕜 m × Fr 𝕜 m) : RowSplitSchwartzMap Ψ p = Ψ (Fin.cons p.1 p.2 : Mx (m + 1) 𝕜) := rfl

theorem continuous_additiveCharacter₅ : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp RCLike.continuous_re))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem cov (hlin : ArchimedeanRankinSelberg.St_lin) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (x : GL (Fin (m + 1)) 𝕜) (G : RowVectorSpace 𝕜 m → ℂ) (hG : Continuous G) :
    ∫ c, G (c ᵥ* x.val) ∂(Measure.pi fun _ => μ) = (((md x.val.det)⁻¹ : ℝ) : ℂ) * ∫ z, G z ∂(Measure.pi fun _ => μ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨-, -, -, h4⟩ := hlin 𝕜 μ hμ 1 (m + 1)
  have h4 := h4 x
  let φ := MeasurableEquiv.funUnique (Fin 1) (RowVectorSpace 𝕜 m)
  have hφ : MeasurePreserving φ (muM μ 1 (m + 1)) (Measure.pi fun _ => μ) := measurePreserving_funUnique _ _
  have e0 : ∀ K : RowVectorSpace 𝕜 m → ℂ, ∫ X, K (φ X) ∂muM μ 1 (m + 1) = ∫ c, K c ∂(Measure.pi fun _ => μ) := fun K => hφ.integral_comp φ.measurableEmbedding K
  rw [← e0 (fun c => G (c ᵥ* x.val)), ← e0 G]
  have mT : Measurable (fun X : Fin 1 → Fin (m + 1) → 𝕜 => (of.symm (of X * x.val) : Fin 1 → Fin (m + 1) → 𝕜)) := by
    have : Continuous (fun X : Matrix (Fin 1) (Fin (m + 1)) 𝕜 => X * x.val) := continuous_id.matrix_mul continuous_const
    have h' : Continuous (fun X : Fin 1 → Fin (m + 1) → 𝕜 => (of.symm (of X * x.val) : Fin 1 → Fin (m + 1) → 𝕜)) := this
    exact h'.measurable
  have e1 : ∫ X, G (φ X) ∂((muM μ 1 (m + 1)).map fun X => (of.symm (of X * x.val) : Fin 1 → Fin (m + 1) → 𝕜)) =
      ∫ X, G (φ (of.symm (of X * x.val))) ∂muM μ 1 (m + 1) :=
    integral_map mT.aemeasurable (hG.comp (continuous_apply (default : Fin 1)) : Continuous fun X : Fin 1 → Fin (m + 1) → 𝕜 => G (φ X)).aestronglyMeasurable
  have e2 : ∀ X : Fin 1 → Fin (m + 1) → 𝕜, φ (of.symm (of X * x.val)) = φ X ᵥ* x.val := fun X => by
    funext j
    simp [φ, MeasurableEquiv.funUnique, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  simp_rw [← e2]
  rw [← e1, h4, integral_smul_measure]
  have hp : 0 ≤ (md x.val.det)⁻¹ := inv_nonneg.2 (by unfold md; positivity)
  rw [pow_one, ENNReal.toReal_ofReal hp]
  simp

theorem f2_eq (hlin : ArchimedeanRankinSelberg.St_lin) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (Ψ : 𝓢(Mx (m + 1) 𝕜, ℂ)) (x : GL (Fin (m + 1)) 𝕜) :
    f2 μ Ψ x = (((md x.val.det)⁻¹ : ℝ) : ℂ) * ∫ z, RowSplitSchwartzMap Ψ (z, fun i : Fin m => x.val i.castSucc) * ek (∑ i, z i * x⁻¹.val i 0) ∂(Measure.pi fun _ => μ) := by
  have hG : Continuous (fun z : RowVectorSpace 𝕜 m => RowSplitSchwartzMap Ψ (z, fun i : Fin m => x.val i.castSucc) * ek (∑ i, z i * x⁻¹.val i 0)) := by
    refine ((RowSplitSchwartzMap Ψ).continuous.comp (continuous_id.prodMk continuous_const)).mul (continuous_additiveCharacter₅.comp ?_)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  rw [← cov hlin μ hμ x _ hG]
  unfold f2
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  have : ∑ i, (c ᵥ* x.val) i * x⁻¹.val i 0 = c 0 := by
    have h : ((c ᵥ* x.val) ᵥ* x⁻¹.val) 0 = c 0 := by
      rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
    simpa [Matrix.vecMul, dotProduct] using h
  simp only [this, Pt_apply]

end GeneralLinearForms.Proofs₂.PartialFourierIntegrability
