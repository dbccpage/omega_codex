import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.ShearsAndScalings
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.TriangularCoordinates

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem modulus_mul₇ (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]
theorem md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 h) _
theorem modulus_nonneg₅ (x : 𝕜) : 0 ≤ md x := by unfold md; positivity
theorem continuous_modulus_rclike : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

theorem cont_ent (a b : Fin n) : Continuous fun g : GL (Fin n) 𝕜 => g.val a b :=
  Continuous.matrix_elem Units.continuous_val a b

instance gl_sc : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

theorem cont_det : Continuous fun g : GL (Fin n) 𝕜 => g.val.det := Units.continuous_val.matrix_det

theorem measurableSet_upperTriangular [MeasurableSpace 𝕜] [BorelSpace 𝕜] : MeasurableSet {p : GL (Fin n) 𝕜 | IsUpperTriangularGL p} := by
  have : {p : GL (Fin n) 𝕜 | IsUpperTriangularGL p} = ⋂ a : Fin n, ⋂ b : Fin n, {p | b < a → p.val a b = 0} := by ext p; simp [IsUpperTriangularGL]
  rw [this]
  refine (isClosed_iInter fun a => isClosed_iInter fun b => ?_).measurableSet
  by_cases h : b < a
  · simpa [h] using isClosed_eq (cont_ent a b) continuous_const
  · simp [h]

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
      funext M; simp only [Set.domRestrict_apply]; unfold gm; exact dif_neg M.2
    rw [this]; exact measurable_const

theorem measurable_NM_apply (a b : Fin n) : Measurable fun u : UpperEntryIndex n → 𝕜 => UnipotentMatrixOfEntries u a b := by
  rcases lt_trichotomy a b with h | h | h
  · simp only [NM_apply_of_lt _ h]; exact measurable_pi_apply _
  · subst h; simp only [NM_apply_diag]; exact measurable_const
  · simp only [NM_apply_eq_zero_of_gt _ h]; exact measurable_const

theorem nN_meas : Measurable (nN : (UpperEntryIndex n → 𝕜) → GL (Fin n) 𝕜) := by
  unfold nN
  refine gm_meas.comp (measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_)
  exact measurable_NM_apply a b

theorem measurable_Ph₂ : Measurable fun x : (UpperEntryIndex n → 𝕜) × (Fin n → 𝕜) => TriangularCoordinateMap x.1 x.2 := by
  unfold TriangularCoordinateMap
  refine (nN_meas.comp measurable_fst).mul (gm_meas.comp ?_)
  refine measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_
  by_cases h : a = b
  · subst h; simp only [diagonal, of_symm_apply, of_apply, if_true]; exact (measurable_pi_apply a).comp measurable_snd
  · simp [diagonal, h]

theorem measurable_fL (p : GL (Fin n) 𝕜) (i : UpperEntryIndex n) : Measurable (fL p i) := by
  unfold fL
  exact (Finset.measurable_sum _ fun c _ => (measurable_NM_apply c _).const_mul _).div_const _

theorem fR_meas (p : GL (Fin n) 𝕜) (t : Fin n → 𝕜) (i : UpperEntryIndex n) : Measurable (fR p t i) := by
  unfold fR
  exact (Finset.measurable_sum _ fun c _ => ((measurable_NM_apply _ c).mul_const _).mul_const _).div_const _

def wr (t : Fin n → 𝕜) : ℝ := ∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)
def W (t : Fin n → 𝕜) : ℝ≥0∞ := ENNReal.ofReal (wr t)

theorem wr_pos_of_ne_zero {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) : 0 < wr t := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (md_pos (h i)) _
theorem torusWeight_mul (d t : Fin n → 𝕜) : wr (fun i => d i * t i) = wr d * wr t := by
  unfold wr; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [modulus_mul₇, Real.mul_rpow (modulus_nonneg₅ _) (modulus_nonneg₅ _)]
theorem W_meas : Measurable (W : (Fin n → 𝕜) → ℝ≥0∞) := by
  unfold W wr
  exact (Finset.measurable_prod _ fun i _ => ((continuous_modulus_rclike.measurable.comp (measurable_pi_apply i)).pow_const _)).ennreal_ofReal

variable (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem borelMeasure_eq_map_prod : mB μ n = ((Measure.pi fun _ : UpperEntryIndex n => μ).prod ((Measure.pi fun _ : Fin n => μ).withDensity W)).map fun x => TriangularCoordinateMap x.1 x.2 := rfl

theorem H_meas {F : GL (Fin n) 𝕜 → ℝ≥0∞} (hF : Measurable F) : Measurable fun t : Fin n → 𝕜 => ∫⁻ u, F (TriangularCoordinateMap u t) ∂(Measure.pi fun _ : UpperEntryIndex n => μ) :=
  (hF.comp measurable_Ph₂).lintegral_prod_left'

theorem formula {F : GL (Fin n) 𝕜 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂mB μ n = ∫⁻ t, (∫⁻ u, F (TriangularCoordinateMap u t) ∂(Measure.pi fun _ : UpperEntryIndex n => μ)) * W t ∂(Measure.pi fun _ : Fin n => μ) := by
  rw [borelMeasure_eq_map_prod, lintegral_map hF measurable_Ph₂, lintegral_prod_symm (fun x : (UpperEntryIndex n → 𝕜) × (Fin n → 𝕜) => F (TriangularCoordinateMap x.1 x.2)) (hF.comp measurable_Ph₂).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ W_meas (H_meas μ hF)]
  simp only [Pi.mul_apply, mul_comm]

theorem ae_ne : ∀ᵐ t : Fin n → 𝕜 ∂(Measure.pi fun _ : Fin n => μ), ∀ i, t i ≠ 0 :=
  ae_all_iff.2 fun i => Measure.ae_eval_ne _ i 0

end GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
