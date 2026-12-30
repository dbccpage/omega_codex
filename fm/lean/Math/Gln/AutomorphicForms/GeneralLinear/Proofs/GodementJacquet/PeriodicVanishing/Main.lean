import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PeriodicVanishing.MeasurablePairing
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PeriodicVanishing.IntervalFunction

open MeasureTheory Complex BoundedContinuousFunction Filter Topology

namespace GeneralLinearForms.GodementJacquet.PeriodicFourierVanishing

open GeneralLinearForms.GodementJacquet

theorem main : St_per := by
  intro X _ μ l F w c hl hw hc hint hsh hfour
  have : Fact (0 < w) := ⟨hw⟩
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  set y0 : ℂ := Complex.log c / w with hy0d
  have hy0 : exp (y0 * w) = c := by rw [hy0d, div_mul_cancel₀ _ hw', exp_log hc]
  have hS : MeasurableSet {x | l x ∈ Set.Ico 0 w} := hl measurableSet_Ico
  have hq : Measurable fun x => (l x : AddCircle w) := AddCircle.measurable_mk'.comp hl
  have hbd : ∀ u : ℝ, 0 ≤ u → u ≤ w →
      ‖exp (y0 * u)‖ ≤ Real.exp (|y0.re| * w) ∧ ‖exp (-y0 * u)‖ ≤ Real.exp (|y0.re| * w) := by
    intro u h0 h1
    have r1 : (y0 * (u : ℂ)).re = y0.re * u := by simp
    have r2 : (-y0 * (u : ℂ)).re = -y0.re * u := by simp
    rw [Complex.norm_exp, Complex.norm_exp, r1, r2]
    constructor <;> apply Real.exp_le_exp.mpr
    · calc y0.re * u ≤ |y0.re| * u := mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |y0.re| * w := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · calc -y0.re * u ≤ |y0.re| * u := mul_le_mul_of_nonneg_right (neg_le_abs _) h0
        _ ≤ |y0.re| * w := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hF : Integrable F (μ.restrict {x | l x ∈ Set.Ico 0 w}) :=
    (hint 0 w).mono_set fun x hx => Set.Ico_subset_Icc_self hx
  have hG : Integrable (fun x => F x * exp (-y0 * l x)) (μ.restrict {x | l x ∈ Set.Ico 0 w}) :=
    hF.mul_bdd ((measurable_const.mul (Complex.measurable_ofReal.comp hl)).cexp).aestronglyMeasurable
      ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun x hx => (hbd (l x) hx.1 hx.2.le).2))
  have hfn : ∀ n : ℤ, ∫ x, (F x * exp (-y0 * l x)) * fourier n (l x : AddCircle w)
      ∂(μ.restrict {x | l x ∈ Set.Ico 0 w}) = 0 := by
    intro n
    have hyn : exp ((y0 - 2 * (Real.pi : ℂ) * I * n / w) * w) = c := by
      have e : (y0 - 2 * (Real.pi : ℂ) * I * n / w) * w = y0 * w - n * (2 * (Real.pi : ℂ) * I) := by
        rw [sub_mul]; congr 1; rw [div_mul_cancel₀ _ hw']; ring
      rw [e, exp_sub, hy0, exp_int_mul_two_pi_mul_I, div_one]
    refine Eq.trans ?_ (hfour _ hyn)
    congr 1; funext x
    rw [fourier_coe_apply, mul_assoc, ← exp_add]
    congr 2; ring
  have hcont : ∀ f : AddCircle w →ᵇ ℝ, ∫ x, (F x * exp (-y0 * l x)) * ((f (l x : AddCircle w) : ℝ) : ℂ)
      ∂(μ.restrict {x | l x ∈ Set.Ico 0 w}) = 0 := fun f =>
    four_all _ _ hq _ hG hfn ⟨fun y => (f y : ℂ), continuous_ofReal.comp f.continuous⟩
  have hbm : ∀ ψ : AddCircle w → ℂ, Measurable ψ → ∀ C, (∀ y, ‖ψ y‖ ≤ C) →
      ∫ x, (F x * exp (-y0 * l x)) * ψ (l x : AddCircle w) ∂(μ.restrict {x | l x ∈ Set.Ico 0 w}) = 0 :=
    fun ψ hψ C hC => complex_pairing_eq_zero_of_bounded_measurable _ _ hq _ hG hcont ψ hψ C hC
  have hwin : ∀ s t, 0 ≤ s → s ≤ t → t ≤ w → ∫ x in {x | l x ∈ Set.Ico s t}, F x ∂μ = 0 := by
    intro s t h0 h1 h2
    let ψ : AddCircle w → ℂ := fun θ => (Set.Ico s t).indicator (fun u : ℝ => exp (y0 * u))
      ((AddCircle.measurableEquivIco w 0 θ : Set.Ico 0 (0 + w)) : ℝ)
    have hψ : Measurable ψ :=
      (Measurable.indicator (show Measurable fun u : ℝ => exp (y0 * (u : ℂ)) from
        (measurable_const.mul Complex.measurable_ofReal).cexp) measurableSet_Ico).comp
        (measurable_subtype_coe.comp (AddCircle.measurableEquivIco w 0).measurable)
    have hψb : ∀ θ, ‖ψ θ‖ ≤ Real.exp (|y0.re| * w) := fun θ => by
      have hm := (AddCircle.measurableEquivIco w 0 θ).2
      exact le_trans (norm_indicator_le_norm_self _ _) (hbd _ hm.1 (by linarith [hm.2])).1
    have key := hbm ψ hψ _ hψb
    have hT : MeasurableSet {x | l x ∈ Set.Ico s t} := hl measurableSet_Ico
    have hTS : {x | l x ∈ Set.Ico s t} ⊆ {x | l x ∈ Set.Ico 0 w} := fun x hx =>
      ⟨h0.trans hx.1, hx.2.trans_le h2⟩
    refine Eq.trans ?_ key
    rw [← Set.inter_eq_right.mpr hTS, ← setIntegral_indicator hT]
    apply setIntegral_congr_fun hS
    intro x hx
    have e : ((AddCircle.measurableEquivIco w 0 (l x : AddCircle w) : Set.Ico 0 (0 + w)) : ℝ) = l x := by
      show ((AddCircle.equivIco w 0 (l x : AddCircle w)) : ℝ) = l x
      rw [AddCircle.equivIco_coe_eq (by rw [zero_add]; exact hx)]
    simp only [ψ, e]
    by_cases hxT : l x ∈ Set.Ico s t
    · rw [Set.indicator_of_mem hxT, Set.indicator_of_mem (show x ∈ {x | l x ∈ Set.Ico s t} from hxT),
        mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
    · rw [Set.indicator_of_notMem hxT,
        Set.indicator_of_notMem (show x ∉ {x | l x ∈ Set.Ico s t} from hxT), mul_zero]
  have hZ : ∀ a b, ∫ x in {x | l x ∈ Set.Ico a b}, F x ∂μ = 0 := by
    refine win (N := fun a b => ∫ x in {x | l x ∈ Set.Ico a b}, F x ∂μ) hw hc ?_ ?_ hsh hwin
    · intro a m b hab hmb
      beta_reduce
      have e : {x | l x ∈ Set.Ico a b} = {x | l x ∈ Set.Ico a m} ∪ {x | l x ∈ Set.Ico m b} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        rw [← Set.mem_union, Set.Ico_union_Ico_eq_Ico hab hmb]
      rw [e]
      exact setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by
          simp only [Set.mem_ofPred_eq, Set.mem_Ico] at h1 h2; linarith [h1.2, h2.1])
        (hl measurableSet_Ico) ((hint a m).mono_set fun x hx => Set.Ico_subset_Icc_self hx)
        ((hint m b).mono_set fun x hx => Set.Ico_subset_Icc_self hx)
    · intro a b hab
      beta_reduce
      have e : {x | l x ∈ Set.Ico a b} = ∅ := by rw [Set.Ico_eq_empty (not_lt.mpr hab)]; simp
      rw [e, setIntegral_empty]
  intro a b
  have hsm : ∀ n : ℕ, MeasurableSet {x | l x ∈ Set.Ico a (b + 1 / ((n : ℝ) + 1))} := fun n =>
    hl measurableSet_Ico
  have hanti : Antitone fun n : ℕ => {x | l x ∈ Set.Ico a (b + 1 / ((n : ℝ) + 1))} := by
    intro n m hnm x hx
    refine ⟨hx.1, hx.2.trans_le ?_⟩
    have : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    linarith [one_div_le_one_div_of_le (by positivity : (0:ℝ) < (n : ℝ) + 1) this]
  have hinter : (⋂ n : ℕ, {x | l x ∈ Set.Ico a (b + 1 / ((n : ℝ) + 1))}) = {x | l x ∈ Set.Icc a b} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_⟩
      rcases le_or_gt (l x) b with hle | hlt
      · exact hle
      · exfalso
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        linarith [(h n).2]
    · rintro ⟨h1, h2⟩ n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨h1, by linarith⟩
  have hlim := tendsto_setIntegral_of_antitone (μ := μ) (f := F) hsm hanti
    ⟨0, (hint a _).mono_set fun x hx => Set.Ico_subset_Icc_self hx⟩
  rw [hinter] at hlim
  have hc0 : (fun n : ℕ => ∫ x in {x | l x ∈ Set.Ico a (b + 1 / ((n : ℝ) + 1))}, F x ∂μ) = fun _ => 0 :=
    funext fun n => hZ _ _
  rw [hc0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end GeneralLinearForms.GodementJacquet.PeriodicFourierVanishing
