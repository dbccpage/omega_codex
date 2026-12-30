import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.InverseColumn

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.PartialFourierIntegrability GeneralLinearForms.Proofs₂.LastRowContinuity

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem extendByZero_val₃ {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (y : GL (Fin n) 𝕜) : ex0 F (y.val : Mx n 𝕜) = F y := by
  have h : IsUnit (of (y.val : Mx n 𝕜)) := y.isUnit
  unfold ex0; rw [dif_pos h]; congr 1; ext1; rfl

theorem norm_additiveCharacter₃ (x : 𝕜) : ‖ek x‖ = 1 := by
  unfold ek
  have : (2 * (Real.pi : ℂ) * I * (dd 𝕜 : ℂ) * ((RCLike.re x : ℝ) : ℂ)) = ((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem addChar_add_eq_mul₂ (x y : 𝕜) : ek (x + y) = ek x * ek y := by
  unfold ek; rw [← Complex.exp_add]; congr 1; rw [map_add]; push_cast; ring

theorem modulus_sign_val_mul (t : 𝕜) (n : ℕ) : md ((eps 𝕜 n).val * t) = md t := by
  unfold md eps; simp [norm_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem in_cons (μ : Measure 𝕜) [SigmaFinite μ] (n : ℕ) (f : (Fin (n + 1) → 𝕜) → ℂ) (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) => μ)) :
    ∫ z, f z ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ t, ∫ c, f (Fin.cons t c) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝕜) 0).symm.measurableEmbedding
  rw [← mp.integral_comp e f, integral_prod (fun a => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝕜) 0).symm a)) ((mp.integrable_comp_emb e).2 hf)]
  refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun c => ?_))
  simp only
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

theorem four (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (Φ : 𝓢(Fin (l + 2) → 𝕜, ℂ)) (r : 𝕜) :
    ∫ z, Φ z * ek (z 0 * (-r) + z 1) ∂(Measure.pi fun _ : Fin (l + 2) => μ) = F1 μ (ph μ Φ) (-r) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hi : Integrable (fun z : Fin (l + 2) → 𝕜 => Φ z * ek (z 0 * (-r) + z 1)) (Measure.pi fun _ : Fin (l + 2) => μ) := by
    refine Φ.integrable.mul_bdd (c := 1) ?_ (Eventually.of_forall fun z => (norm_additiveCharacter₃ _).le)
    exact (continuous_additiveCharacter₅.comp (((continuous_apply 0).mul continuous_const).add (continuous_apply 1))).aestronglyMeasurable
  rw [in_cons μ (l + 1) _ hi]
  unfold F1 ph
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  have e1 : (Fin.cons t c : Fin (l + 2) → 𝕜) 1 = c 0 := rfl
  simp only [Fin.cons_zero, e1, addChar_add_eq_mul₂]
  ring

end GeneralLinearForms.Proofs₂.RowReductionRightSide
