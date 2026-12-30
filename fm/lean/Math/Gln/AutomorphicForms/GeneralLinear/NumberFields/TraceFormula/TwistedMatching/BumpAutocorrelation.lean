import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.UnitGroupFactorisation

open Filter MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.TwistedTrace.BumpAutocorrelation
open GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
open scoped Pointwise

theorem bump [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ν : Measure Aˣ) [ν.IsHaarMeasure] : ∀ 𝒪 ∈ 𝓝 1, ∀ ψ : Aˣ → ℂ, Continuous ψ → ψ 1 ≠ 0 →
    ∃ β F, IsSmoothCompactSupportOnUnits ∞ β ∧ IsSmoothCompactSupportOnUnits ∞ F ∧ tsupport F ⊆ 𝒪 ∧ ∫ g, β g * ψ g ∂ν ≠ 0 ∧ ∀ t, F t = ∫ g, β g * conj (β (g * t)) ∂ν := by
  intro 𝒪 hO ψ hψ h1
  borelize A
  have hE := Units.isOpenEmbedding_val (R := A)
  obtain ⟨V, hV, hVO⟩ := exists_nhds_split_inv hO
  have hp : Continuous fun g => (ψ g / ψ 1).re := by fun_prop
  have hW : {g | 0 < (ψ g / ψ 1).re} ∈ 𝓝 (1 : Aˣ) := (isOpen_lt continuous_const hp).mem_nhds (by simp [h1])
  obtain ⟨χ, hU, hK, hχ, h01, hχ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hE.image_mem_nhds.2 (inter_mem (inv_mem_nhds_one _ hV) hW))
  replace hK : IsCompact (tsupport χ) := hK
  have hS := cpt_pre hK (hU.trans (by rintro _ ⟨g, -, rfl⟩; exact g.isUnit))
  have hSV : ∀ g ∈ (Units.val ⁻¹' tsupport χ : Set Aˣ), g⁻¹ ∈ V ∧ 0 < (ψ g / ψ 1).re := fun g hg => by
    obtain ⟨g', h, e⟩ := hU hg
    rw [← Units.ext e]; exact h
  have h0 : ∀ g ∉ (Units.val ⁻¹' tsupport χ : Set Aˣ), χ g.val = 0 := fun g hg => by_contra fun h => hg (subset_tsupport _ h)
  generalize (Units.val ⁻¹' tsupport χ : Set Aˣ) = S at hS hSV h0
  have hB : ContDiff ℝ ∞ fun y => (χ y : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
  have hcv : Continuous fun g : Aˣ => χ g.val := hχ.continuous.comp hE.continuous
  have hβ : HasCompactSupport fun g : Aˣ => (χ g.val : ℂ) := HasCompactSupport.intro hS fun g hg => by simp [h0 g hg]
  have hT : tsupport (fun t : Aˣ => ∫ g, (χ g.val : ℂ) * conj (χ (g * t).val : ℂ) ∂ν) ⊆ S⁻¹ * S := by
    refine closure_minimal (fun t ht => by_contra fun hn => ht ?_) (hS.inv.mul hS).isClosed
    refine integral_eq_zero_of_ae (.of_forall fun g => ?_)
    by_cases hg : g ∈ S
    · have : g * t ∉ S := fun h => hn ⟨g⁻¹, by simpa using hg, _, h, by simp⟩
      simp only [h0 _ this]; simp
    · simp [h0 g hg]
  refine ⟨fun g => χ g.val, _, ⟨hβ, _, hB, fun _ => rfl⟩, ⟨(hS.inv.mul hS).of_isClosed_subset (isClosed_tsupport _) hT, ?_⟩, hT.trans ?_, fun h => ?_, fun _ => rfl⟩
  · have : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hS.measure_lt_top⟩
    have h := contDiffOn_convolution_right_with_param_comp (𝕜 := ℝ) (n := ⊤) (μ := (ν.restrict S).map Units.val) (ContinuousLinearMap.mul ℝ ℂ) (s := Set.univ)
      (v := fun _ : A => (0 : A)) contDiffOn_const (f := fun _ => 1) (g := fun p x => (χ (-x) : ℂ) * χ (-x * p)) isOpen_univ hK.neg
      (fun p x _ hx => by rw [show χ (-x) = 0 from by_contra fun h => hx (subset_tsupport _ h)]; simp) (locallyIntegrable_const _)
      ((hB.comp contDiff_snd.neg).mul (hB.comp (contDiff_snd.neg.mul contDiff_fst))).contDiffOn
    refine ⟨_, contDiffOn_univ.1 h, fun t => ?_⟩
    rw [convolution_def, hE.measurableEmbedding.integral_map, setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by simp [h0 g hg]]
    simp
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa using hVO _ (hSV _ ha).1 _ (hSV _ hb).1
  · have hi : Integrable (fun g : Aˣ => (χ g.val : ℂ) * (ψ g / ψ 1)) ν := Continuous.integrable_of_hasCompactSupport (by fun_prop) hβ.mul_right
    have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := ν) (x := 1) (hcv.mul hp)
      (HasCompactSupport.intro hS fun g hg => by simp [h0 g hg]) (fun g => by
        by_cases hg : g ∈ S
        · exact mul_nonneg (h01 ⟨_, rfl⟩).1 (hSV g hg).2.le
        · simp [h0 g hg]) (by simp only [Pi.mul_apply, hχ1]; simp [h1])
    have e := integral_re hi
    simp only [← mul_div_assoc] at e
    rw [integral_div, h] at e
    simp only [mul_div_assoc, RCLike.re_to_complex, Complex.re_ofReal_mul] at e
    exact hpos.ne' (by simpa using e)

end GeneralLinearForms.TwistedTrace.BumpAutocorrelation
