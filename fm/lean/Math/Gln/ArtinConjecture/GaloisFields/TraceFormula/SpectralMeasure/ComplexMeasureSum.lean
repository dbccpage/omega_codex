import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly

theorem g1 {X ι : Type} [MeasurableSpace X] [Countable ι] (νt : ι → Measure X) (dt : ι → X → ℂ)
    (hfin : ∀ t, IsFiniteMeasure (νt t)) (hd : ∀ t, Measurable (dt t)) (hb : ∀ t x, ‖dt t x‖ ≤ 1)
    (hsum : ∑' t, νt t Set.univ ≠ ⊤) :
    ∃ d : X → ℂ, Measurable d ∧ (∀ x, ‖d x‖ ≤ 1) ∧ ∀ F : X → ℂ, Measurable F → (∃ B, ∀ x, ‖F x‖ ≤ B) →
      HasSum (fun t => ∫ x, F x * dt t x ∂νt t) (∫ x, F x * d x ∂(Measure.sum νt)) := by
  set ν := Measure.sum νt with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.sum_apply _ MeasurableSet.univ]; exact lt_top_iff_ne_top.mpr hsum⟩
  have hac : ∀ t, νt t ≪ ν := fun t => Measure.absolutelyContinuous_of_le (Measure.le_sum νt t)
  have hρm : ∀ t, Measurable ((νt t).rnDeriv ν) := fun t => Measure.measurable_rnDeriv _ _
  have hS : Measurable (fun x => ∑' t, (νt t).rnDeriv ν x) := Measurable.ennreal_tsum hρm
  have hsumρ : (fun x => ∑' t, (νt t).rnDeriv ν x) =ᵐ[ν] 1 := by
    have h1 : ν.withDensity (fun x => ∑' t, (νt t).rnDeriv ν x) = ν.withDensity 1 := by
      rw [show (fun x => ∑' t, (νt t).rnDeriv ν x) = ∑' t, (νt t).rnDeriv ν from
        funext fun x => ENNReal.tsum_apply.symm]
      rw [withDensity_tsum hρm, withDensity_one]
      conv_rhs => rw [hν]
      congr 1; funext t; exact Measure.withDensity_rnDeriv_eq _ _ (hac t)
    exact (withDensity_eq_iff_of_sigmaFinite hS.aemeasurable measurable_const.aemeasurable).mp h1
  set G := {x | ∑' t, (νt t).rnDeriv ν x = 1} with hGdef
  have hG : MeasurableSet G := hS (measurableSet_singleton 1)
  have hGae : ∀ᵐ x ∂ν, x ∈ G := hsumρ
  set ρ : ι → X → ℝ := fun t x => if x ∈ G then ((νt t).rnDeriv ν x).toReal else 0 with hρdef
  have hρ0 : ∀ t x, 0 ≤ ρ t x := fun t x => by simp only [hρdef]; split_ifs <;> simp
  have hρmeas : ∀ t, Measurable (ρ t) := fun t => Measurable.ite hG (hρm t).ennreal_toReal measurable_const
  have hρsum : ∀ x, Summable (fun t => ρ t x) ∧ ∑' t, ρ t x ≤ 1 := by
    intro x
    by_cases hx : x ∈ G
    · have hx' : ∑' t, (νt t).rnDeriv ν x = 1 := hx
      have hne : ∀ t, (νt t).rnDeriv ν x ≠ ⊤ := fun t => ne_top_of_le_ne_top ENNReal.one_ne_top
        (hx' ▸ (by refine le_trans ?_ (ENNReal.le_tsum t); exact le_rfl))
      simp only [hρdef, hx, if_true]
      refine ⟨ENNReal.summable_toReal (by rw [hx']; exact ENNReal.one_ne_top), ?_⟩
      rw [← ENNReal.tsum_toReal_eq hne, hx']; simp
    · simp only [hρdef, hx, if_false]; exact ⟨summable_zero, by simp⟩
  have hρae : ∀ t, ρ t =ᵐ[ν] fun x => ((νt t).rnDeriv ν x).toReal := fun t => by
    filter_upwards [hGae] with x hx; simp only [hρdef, hx, if_true]
  have hsm : ∀ x, Summable (fun t => (ρ t x : ℂ) * dt t x) := fun x =>
    Summable.of_norm_bounded (hρsum x).1 (fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 t x)]
      exact mul_le_of_le_one_right (hρ0 t x) (hb t x))
  set dd : X → ℂ := fun x => ∑' t, (ρ t x : ℂ) * dt t x with hdd
  have hddb : ∀ x, ‖dd x‖ ≤ 1 := fun x => by
    have h1 : Summable (fun t => ‖(ρ t x : ℂ) * dt t x‖) := (hsm x).norm
    calc ‖dd x‖ ≤ ∑' t, ‖(ρ t x : ℂ) * dt t x‖ := norm_tsum_le_tsum_norm h1
      _ ≤ ∑' t, ρ t x := by
          apply Summable.tsum_le_tsum _ h1 (hρsum x).1
          intro t
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 t x)]
          exact mul_le_of_le_one_right (hρ0 t x) (hb t x)
      _ ≤ 1 := (hρsum x).2
  have hddm : Measurable dd := by
    apply measurable_of_tendsto_metrizable' atTop (f := fun s : Finset ι => fun x => ∑ t ∈ s, (ρ t x : ℂ) * dt t x)
    · intro s
      exact Finset.measurable_sum _ fun t _ => (Complex.measurable_ofReal.comp (hρmeas t)).mul (hd t)
    · exact tendsto_pi_nhds.mpr fun x => (hsm x).hasSum
  refine ⟨dd, hddm, hddb, fun F hF ⟨B, hB⟩ => ?_⟩
  have hIntg : ∀ t, Integrable (fun x => F x * ((ρ t x : ℂ) * dt t x)) ν := fun t => by
    refine Integrable.of_bound (hF.mul ((Complex.measurable_ofReal.comp (hρmeas t)).mul (hd t))).aestronglyMeasurable
      |B| (Eventually.of_forall fun x => ?_)
    have h1 : ρ t x ≤ 1 := le_trans ((hρsum x).1.le_tsum t (fun s _ => hρ0 s x)) (hρsum x).2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 t x)]
    have := hB x
    have h2 := hb t x
    have : ‖F x‖ ≤ |B| := this.trans (le_abs_self B)
    have h3 : ρ t x * ‖dt t x‖ ≤ 1 := by nlinarith [hρ0 t x, norm_nonneg (dt t x)]
    nlinarith [norm_nonneg (F x), hρ0 t x, norm_nonneg (dt t x)]
  have hI : ∀ t, ∫ x, F x * ((ρ t x : ℂ) * dt t x) ∂ν = ∫ x, F x * dt t x ∂νt t := fun t => by
    rw [← integral_rnDeriv_smul (hac t)]
    apply integral_congr_ae
    filter_upwards [hρae t] with x hx
    rw [hx, Complex.real_smul]; ring
  have hIn : ∀ t, ∫ x, ‖F x * ((ρ t x : ℂ) * dt t x)‖ ∂ν ≤ |B| * (νt t Set.univ).toReal := by
    intro t
    calc ∫ x, ‖F x * ((ρ t x : ℂ) * dt t x)‖ ∂ν ≤ ∫ x, |B| * ρ t x ∂ν := by
          have hρi : Integrable (ρ t) ν := Integrable.of_bound (hρmeas t).aestronglyMeasurable 1
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (hρ0 t x)]
              exact le_trans ((hρsum x).1.le_tsum t (fun s _ => hρ0 s x)) (hρsum x).2)
          apply integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) (hρi.const_mul |B|)
          refine Eventually.of_forall fun x => ?_
          show ‖F x * ((ρ t x : ℂ) * dt t x)‖ ≤ |B| * ρ t x
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 t x)]
          have := (hB x).trans (le_abs_self B)
          have h2 := hb t x
          have h3 : ρ t x * ‖dt t x‖ ≤ ρ t x := mul_le_of_le_one_right (hρ0 t x) h2
          exact mul_le_mul this h3 (mul_nonneg (hρ0 t x) (norm_nonneg _)) (abs_nonneg B)
      _ = |B| * (νt t Set.univ).toReal := by
          rw [integral_const_mul]
          congr 1
          rw [integral_congr_ae (hρae t)]
          have := integral_rnDeriv_smul (hac t) (f := fun _ : X => (1 : ℝ))
          simp only [smul_eq_mul, mul_one, integral_const, smul_eq_mul] at this
          rw [this]; simp [Measure.real]
  have hsumI : Summable (fun t => ∫ x, ‖F x * ((ρ t x : ℂ) * dt t x)‖ ∂ν) := by
    apply Summable.of_nonneg_of_le (fun t => integral_nonneg fun x => norm_nonneg _) hIn
    exact (ENNReal.summable_toReal hsum).mul_left |B|
  have h := hasSum_integral_of_summable_integral_norm hIntg hsumI
  simp only [hI] at h
  have e : ∫ x, F x * dd x ∂ν = ∫ a, ∑' i, F a * ((ρ i a : ℂ) * dt i a) ∂ν := by
    congr 1; funext x
    show F x * ∑' t, (ρ t x : ℂ) * dt t x = _
    rw [tsum_mul_left]
  rw [e]; exact h
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
