import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.WeakEquations
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RadialIntegrand

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformFubini
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.CharacterPolarCoordinates

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

instance sc : SecondCountableTopology 𝕜ˣ := Units.isEmbedding_val₀.secondCountableTopology
instance lc : LocallyCompactSpace 𝕜ˣ := Units.isOpenEmbedding_val.locallyCompactSpace

lemma sf [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure] : SigmaFinite ν := inferInstance
lemma mm [BorelSpace 𝕜ˣ] : MeasurableMul₂ 𝕜ˣ := inferInstance

def Hh (r : ℝ) : ℝ := if r ≤ 1 then 1 else r ^ (-2 : ℝ)

lemma integrableOn_Hh_Ioi : IntegrableOn Hh (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_fun (f := fun _ => (1 : ℝ)) ?_ (fun r hr => ?_) measurableSet_Ioc
    · exact integrableOn_const (by simp)
    · simp [Hh, hr.2]
  · refine IntegrableOn.congr_fun (f := fun r => r ^ (-2 : ℝ)) ?_ (fun r hr => ?_) measurableSet_Ioi
    · exact integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    · have : ¬ r ≤ 1 := not_le.2 hr
      simp [Hh, this]

lemma kdI (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ)
    (hk : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν) (k : 𝕜ˣ → ℂ) (h : IsRapidDecayAtZeroAndInfinity k) : Integrable k ν := by
  obtain ⟨hc, hb⟩ := h
  obtain ⟨C1, h1⟩ := hb 1
  obtain ⟨C2, h2⟩ := hb (-1)
  have hI : Integrable (fun t : 𝕜ˣ => (fun r : ℝ => ((Hh r * r : ℝ) : ℂ)) (md t.val)) ν := by
    rw [← (hk _).1]; unfold IUc
    rw [integrand (fun r : ℝ => ((Hh r * r : ℝ) : ℂ))]
    refine integrable_comp_modulus_of_integrableOn_Ioi μ (fun r : ℝ => ((Hh r * r : ℝ) : ℂ) / r) ?_
    refine IntegrableOn.congr_fun (f := fun r => ((Hh r : ℝ) : ℂ)) (integrableOn_Hh_Ioi.ofReal (𝕜 := ℂ)) (fun r hr => ?_) measurableSet_Ioi
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    push_cast
    field_simp
  refine (hI.const_mul ((|C1| + |C2| : ℝ) : ℂ)).mono hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hp : 0 < md t.val := by
    unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _
  have hH : 0 ≤ Hh (md t.val) := by
    unfold Hh; split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg hp.le _
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)), abs_of_nonneg (mul_nonneg hH hp.le)]
  by_cases hm : md t.val ≤ 1
  · have : Hh (md t.val) = 1 := by simp [Hh, hm]
    rw [this, one_mul]
    calc ‖k t‖ ≤ C1 * md t.val ^ (1 : ℝ) := h1 t
      _ = C1 * md t.val := by rw [Real.rpow_one]
      _ ≤ (|C1| + |C2|) * md t.val := by
        refine mul_le_mul_of_nonneg_right ?_ hp.le
        linarith [le_abs_self C1, abs_nonneg C2]
  · have : Hh (md t.val) * md t.val = md t.val ^ (-1 : ℝ) := by
      simp only [Hh, hm, if_false]
      rw [← Real.rpow_add_one hp.ne']; norm_num
    rw [this]
    calc ‖k t‖ ≤ C2 * md t.val ^ (-1 : ℝ) := h2 t
      _ ≤ (|C1| + |C2|) * md t.val ^ (-1 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
        linarith [le_abs_self C2, abs_nonneg C1]

end GeneralLinearForms.Proofs₂.MellinTransformFubini
