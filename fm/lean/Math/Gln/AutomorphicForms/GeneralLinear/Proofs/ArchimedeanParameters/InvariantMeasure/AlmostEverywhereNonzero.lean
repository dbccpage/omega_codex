import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuotientMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.RootCoordinates

open Matrix MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

theorem lint_pi' {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (ι : Type) [Fintype ι]
    (f : ι → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : ι => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card ι) ≃ ι) := ⟨(Fintype.equivFin ι).symm⟩
  have mp := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have hm : Measurable fun x : ι → E => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [← mp.lintegral_comp hm]
  have h1 : ∀ x : Fin (Fintype.card ι) → E, ∏ i, f i ((MeasurableEquiv.piCongrLeft (fun _ : ι => E) e) x i)
      = ∏ j, f (e j) (x j) := by
    intro x
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp_rw [h1]
  rw [GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.lint_pi μ _ (fun j => f (e j)) (fun j => hf _), e.prod_comp (fun i => ∫⁻ x, f i x ∂μ)]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 h) _
theorem local_modulus_nonneg (x : 𝕜) : 0 ≤ md x := by unfold md; positivity
theorem local_modulus_continuous : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

theorem gm_val {M : Mx n 𝕜} (h : IsUnit (of M)) : (gm M).val = of M := by
  unfold gm; rw [dif_pos h]; rfl

instance gl_sc : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

theorem gm_diagonal (t : Fin n → 𝕜) (h : ∀ i, t i ≠ 0) :
    gm (of.symm (diagonal t)) = dg (fun i => Units.mk0 _ (h i)) := by
  have hu : IsUnit (of (of.symm (diagonal t)) : Matrix (Fin n) (Fin n) 𝕜) :=
    ⟨dg (fun i => Units.mk0 _ (h i)), rfl⟩
  exact Units.ext (gm_val hu)

theorem loc (Ψ : GL (Fin n) 𝕜 → ℂ) (q : GL (Fin n) 𝕜 × (Fin n → 𝕜)) (h : ∀ j, q.2 j ≠ 0) :
    ((dl q).toReal : ℂ) * Ψ (tk q) = inI Ψ q.1 q.2 := by
  unfold inI tk dl
  rw [dif_pos h, gm_diagonal _ h, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (local_modulus_nonneg _) _),
    mul_comm]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold mp
  rw [Real.rpow_def_of_pos (md_pos (h j)), Complex.ofReal_exp]
  push_cast
  ring_nf

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem gm_meas : Measurable (gm : Mx n 𝕜 → GL (Fin n) 𝕜) := by
  have hd : Continuous fun M : Mx n 𝕜 => (of M).det := Continuous.matrix_det continuous_id
  have hs : MeasurableSet {M : Mx n 𝕜 | IsUnit (of M)} := by
    have : {M : Mx n 𝕜 | IsUnit (of M)} = {M | (of M).det ≠ 0} := by
      ext M; simp [Matrix.isUnit_iff_isUnit_det]
    rw [this]; exact (isOpen_ne_fun hd continuous_const).measurableSet
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · refine Continuous.measurable ?_
    rw [Units.continuous_iff]
    constructor
    · have : (Units.val ∘ Set.domRestrict {M : Mx n 𝕜 | IsUnit (of M)} gm) = fun M => of M.1 := by
        funext M; exact gm_val M.2
      rw [this]; exact continuous_subtype_val
    · have : (fun M : {M : Mx n 𝕜 | IsUnit (of M)} => ((Set.domRestrict {M : Mx n 𝕜 | IsUnit (of M)} gm M)⁻¹).val)
          = fun M => ((of M.1).det)⁻¹ • (of M.1).adjugate := by
        funext M
        rw [Matrix.coe_units_inv, Set.domRestrict_apply, gm_val M.2, Matrix.inv_def, Ring.inverse_eq_inv']
      rw [this]
      refine Continuous.smul ((hd.comp continuous_subtype_val).inv₀ fun M => ?_) (Continuous.matrix_adjugate continuous_subtype_val)
      exact ((Matrix.isUnit_iff_isUnit_det _).1 M.2).ne_zero
  · have : Set.domRestrict {M : Mx n 𝕜 | IsUnit (of M)}ᶜ gm = fun _ => 1 := by
      funext M
      rw [Set.domRestrict_apply]; unfold gm; exact dif_neg M.2
    rw [this]; exact measurable_const

theorem measurable_tk : Measurable (tk : GL (Fin n) 𝕜 × (Fin n → 𝕜) → GL (Fin n) 𝕜) := by
  unfold tk
  have h1 : Measurable fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) => (of.symm (diagonal p.2) : Mx n 𝕜) := by
    have : Continuous fun t : Fin n → 𝕜 => (of.symm (diagonal t) : Mx n 𝕜) :=
      Continuous.matrix_diagonal continuous_id
    exact this.measurable.comp measurable_snd
  exact (gm_meas.comp h1).mul measurable_fst

theorem measurable_dl : Measurable (dl : GL (Fin n) 𝕜 × (Fin n → 𝕜) → ℝ≥0∞) := by
  unfold dl
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun j _ => ?_)
  exact (local_modulus_continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd)).pow_const _

theorem ae_nz (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin n) 𝕜)) [SFinite ν] (ι : Type) [Fintype ι]
    [SigmaFinite ν] :
    ∀ᵐ p ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ : Fin n => μ)), ∀ i j, (p i).2 j ≠ 0 := by
  have h0 : ∀ᵐ z ∂μ, z ≠ 0 := by simp [ae_iff]
  have h1 : ∀ᵐ t ∂(Measure.pi fun _ : Fin n => μ), ∀ j, t j ≠ 0 :=
    ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) j).ae h0
  have h2 : ∀ᵐ q ∂(ν.prod (Measure.pi fun _ : Fin n => μ)), ∀ j, q.2 j ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae h1
  have i1 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have i2 : SigmaFinite (ν.prod (Measure.pi fun _ : Fin n => μ)) := inferInstance
  exact ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => ν.prod (Measure.pi fun _ : Fin n => μ)) i).ae h2

end GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral
