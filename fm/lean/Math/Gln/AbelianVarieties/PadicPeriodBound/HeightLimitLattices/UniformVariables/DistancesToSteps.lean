import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.NearUniformAgreement
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.FiltrationDistance.IntegralFormula

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.Nm
open AbcFoundations HCone ValLat

theorem rel_le_dist {L : Type} [RkLat L] (x y : Fil L) {a b : ℝ} (h : b < a) :
    rel (x.step a) (y.step b) ≤ dist x y / (a - b) * √(mass L) := by
  obtain ⟨hi, hl⟩ := Fil.integral_d1_le x y
  have h1 : ∫ _t in Ioc b a, rel (x.step a) (y.step b) ≤ ∫ t in Ioc b a, d1 (x.step t) (y.step t) :=
    setIntegral_mono_on (by simp) hi.integrableOn measurableSet_Ioc fun t ht => by
      rw [d1_eq]
      linarith [rel_mono_left (x.anti ht.2) (y.step b), rel_anti_right (x.step t) (y.anti ht.1.le),
        rel_nonneg (y.step t) (x.step t)]
  have h2 := setIntegral_le_integral (s := Ioc b a) hi (.of_forall fun t => d1_nonneg _ _)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le h.le, smul_eq_mul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 h)]
  linarith

theorem gauss_gap {n a c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) : (gaussianReal 0 1).real {z | a ≤ n * z} ≤
    (gaussianReal 0 1).real {z | a + c ≤ n * z} + c / n := by
  have sub : {z | a ≤ n * z} ⊆ {z | a + c ≤ n * z} ∪ Icc (a / n) ((a + c) / n) := fun z hz => by
    rcases le_total (a + c) (n * z) with l | l
    · exact .inl l
    · exact .inr ⟨(div_le_iff₀' hn).2 hz, (le_div_iff₀' hn).2 l⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  have : gaussianReal 0 1 (Icc (a / n) ((a + c) / n)) ≤ volume (Icc (a / n) ((a + c) / n)) := by
    rw [gaussianReal_apply _ one_ne_zero, ← setLIntegral_one]
    refine lintegral_mono fun z => ?_
    rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
    refine mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)) (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    · simp only [NNReal.coe_one, mul_one]; linarith [Real.pi_gt_three]
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  rw [Real.volume_Icc] at this
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (this.trans_eq ?_)
  congr 1; ring

theorem logInt {p x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ p) :
    ((volume.restrict (Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹).real (Ici x) = Real.log (p / x) := by
  have e : Ici x ∩ Ico 1 p = Ico x p := by
    ext t; simp only [mem_inter_iff, mem_Ici, mem_Ico]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h1.trans h.1, h.2⟩⟩
  have hi : IntegrableOn (fun μ : ℝ => μ⁻¹) (Ico x p) :=
    ((continuousOn_inv₀.mono fun t ht => by
      have : x ≤ t := ht.1
      exact (show 0 < t by linarith).ne').integrableOn_Icc (a := x) (b := p)).mono_set Ico_subset_Icc_self
  rw [Measure.real, withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, e,
    ← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ico).2 (.of_forall fun t ht =>
      inv_nonneg.2 (by linarith [ht.1]))), integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2,
    integral_inv_of_pos (by linarith) (by linarith), ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div (by linarith)).2 h2))]

end HeightLimitLattices.Nm
