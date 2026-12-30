import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.FiniteProductIntegral
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.hCS
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem part_le (t : ℝ) (a : B.P → ℂ) (p : B.P) : ‖part 0 t a p‖ ≤ ‖a p‖ := by
  unfold part; split_ifs <;> simp

theorem part_zero (hA : B.toPlaces.HasBoundedNormMultiplicity) (t : ℝ) (a : B.P → ℂ) :
    ∀ p ∉ (finite_setOf_nm_le₂ hA t).toFinset, part 0 t a p = 0 := by
  intro p hp
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
  unfold part; rw [if_neg (fun h => hp h.2)]

theorem sum_nsq_loc_le (a b : B.P → ℂ) (hba : ∀ p, ‖b p‖ ≤ ‖a p‖) (Ps : Finset B.P) (hb : ∀ p ∉ Ps, b p = 0)
    (Vs : Finset B.V) (hPs : ∀ p ∈ Ps, pl p ∈ Vs) (x : ℝ) (hs : Summable fun p => ‖sh a x p‖ ^ 2) :
    ∑ v ∈ Vs, nsq (sh (loc v b) x) ≤ nsq (sh a x) := by
  have e1 : ∀ v, nsq (sh (loc v b) x) = ∑ p ∈ Ps.filter (fun p => pl p = v), ‖sh b x p‖ ^ 2 := by
    intro v
    unfold nsq
    rw [tsum_eq_sum (s := Ps.filter (fun p => pl p = v)) (fun p hp => ?_)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp [sh, loc, (Finset.mem_filter.mp hp).2]
    · unfold sh loc
      by_cases hpv : pl p = v
      · rw [if_pos hpv, hb p fun h => hp (Finset.mem_filter.mpr ⟨h, hpv⟩)]; simp
      · rw [if_neg hpv]; simp
  simp_rw [e1]
  rw [Finset.sum_fiberwise_of_maps_to hPs]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hs.sum_le_tsum Ps fun p _ => sq_nonneg _)
  unfold sh
  rw [norm_mul, norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hba p) (norm_nonneg _)) 2


theorem meanTr_le (hA : B.toPlaces.HasBoundedNormMultiplicity) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (c : Consts)
    {I : W.Fam → B.V → Type} (e : ∀ i v, I i v → grp W.n (B.split v) → ℂ) (s : ∀ i v, I i v → ℕ)
    (hbm : ∀ i v k, BoundedMeasurable (e i v k))
    (horth : ∀ i v k k', ∫ h, conj (e i v k h) * e i v k' h ∂W.hμ v = if k = k' then 1 else 0)
    (hsp : ∀ i v (μ : B.P →₀ ℕ), (∀ p ∈ μ.support, pl p = v) →
      localMonomial₂ W i v μ ∈ Submodule.span ℂ (e i v '' {k | ((B.q v ^ s i v k : ℕ) : ℝ) ≤ len μ}))
    (M K : ℝ) (hK : ∀ i v, ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      ∀ x ≥ (0 : ℝ), ∀ J : Finset (I i v),
        ∑ k ∈ J, ‖∫ h, e i v k h * LocalGroupFactor W i v a h ∂W.hμ v‖ ^ 2 * (B.q v : ℝ) ^ (-2 * x * s i v k) ≤
          (1 + K * (B.q v : ℝ) ^ (-2 : ℝ)) * Real.exp (nsq (sh (loc v a) x)))
    (Sq : ℝ) (hSq : ∀ Vs : Finset B.V, ∑ v ∈ Vs, (B.q v : ℝ) ^ (-2 : ℝ) ≤ Sq)
    (i : W.Fam) (l : ℝ) (hl : 1 ≤ l) (f : W.K → ℂ) (hf : f ∈ W.LenK i l) (a : B.P → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (x : ℝ) (hx : 0 ≤ x)
    (hs : Summable fun p => ‖sh a x p‖ ^ 2) (t : ℕ) :
    ‖W.meanTr i f t a‖ ≤ Real.exp (|K| * Sq / 2) * W.integralLpNorm 2 f * l ^ x * Real.exp (nsq (sh a x) / 2) := by
  set b := part 0 (t : ℝ) a with hbdef
  have hba : ∀ p, ‖b p‖ ≤ ‖a p‖ := part_le _ a
  have hbM : ∀ p, ‖b p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2) := fun p => (hba p).trans (ha p)
  set Ps := (finite_setOf_nm_le₂ hA t).toFinset with hPsdef
  have hb : ∀ p ∉ Ps, b p = 0 := part_zero hA _ a
  set Vs := (finV hA (max l t)).toFinset with hVsdef
  have hPs : ∀ p ∈ Ps, pl p ∈ Vs := by
    intro p hp
    simp only [hPsdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    simp only [hVsdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact le_trans (by exact_mod_cast residueCard_le_primeNorm p) (hp.trans (le_max_right _ _))
  have hVs : ∀ v, (B.q v : ℝ) ≤ l → v ∈ Vs := by
    intro v hv
    simp only [hVsdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact hv.trans (le_max_left _ _)
  obtain ⟨F, hF, rfl⟩ := exists_mem_span_of_bounded_length W (q_two hA) e s hsp i l Vs hVs f hf
  obtain ⟨α, hαS, hαF⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hF
  have hFe : F = fun y => ∑ k ∈ α.support, α k * E (fun v : Vs => e i v.1) k y := by
    rw [← hαF, Finsupp.linearCombination_apply, Finsupp.sum]
    funext y; simp [Finset.sum_apply]
  haveI : ∀ v : Vs, IsProbabilityMeasure (W.hμ v.1) := fun v => hp v.1
  have hon : IsLocalOrthonormalSystem (fun v : Vs => W.hμ v.1) (fun v : Vs => e i v.1) := ⟨fun v k => hbm i v.1 k, fun v k k' => horth i v.1 k k'⟩
  have hVv : ∀ v : Vs, BoundedMeasurable (LocalGroupFactor W i v.1 b) := fun v => BM_localGroupFactor W i v.1 b Ps hb
  have hFbm : BoundedMeasurable F := by
    rw [hFe]; exact BoundedMeasurable.sum _ fun k _ => (BoundedMeasurable.const (α k)).mul (boundedMeasurable_product_system _ hon k)
  have hVb : BoundedMeasurable (fun y : (∀ v : Vs, grp W.n (B.split v.1)) => ∏ v, LocalGroupFactor W i v.1 b (y v)) :=
    BoundedMeasurable.prod Finset.univ fun v _ => ⟨(hVv v).1.comp (measurable_pi_apply v), (hVv v).2.choose,
      fun g => (hVv v).2.choose_spec (g v)⟩
  have hmean : W.meanTr i (fun g => F fun v => g v.1) t a =
      ∫ y, F y * ∏ v, LocalGroupFactor W i v.1 b (y v) ∂Measure.pi (fun v : Vs => W.hμ v.1) := by
    unfold TowerWithFamilies.meanTr
    have e1 : ∀ g : W.K, W.NormalizedExponentialFunction i b g = ∏ v : Vs, LocalGroupFactor W i v.1 b (g v.1) := fun g => by
      rw [Vf_eq_prod_localGroupFactor W i b Vs Ps hb hPs g, ← Finset.prod_coe_sort Vs]
    simp_rw [← hbdef, e1]
    exact integral_restrict_eq_integral_pi W hp Vs (fun y => F y * ∏ v, LocalGroupFactor W i v.1 b (y v)) (hFbm.mul hVb).1
  have hnrm : W.integralLpNorm 2 (fun g => F fun v => g v.1) =
      Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂Measure.pi (fun v : Vs => W.hμ v.1)) := by
    unfold TowerWithFamilies.integralLpNorm
    simp_rw [Real.rpow_two]
    rw [integral_restrict_eq_integral_pi_real W hp Vs (fun y => ‖F y‖ ^ 2) (hFbm.1.norm.pow_const 2), Real.sqrt_eq_rpow]
  rw [hmean, hnrm, hFe]
  have hR := cs_main (fun v : Vs => W.hμ v.1) hon (fun v : Vs => LocalGroupFactor W i v.1 b) hVv α.support α
    (fun v => α.support.image fun k => k v) (fun k hk v => Finset.mem_image_of_mem _ hk)
    (fun v => (B.q v.1 : ℝ)) (fun v => by have := q_two hA v.1; exact_mod_cast (by omega : 1 ≤ B.q v.1))
    (fun v => s i v.1) l x hx (by linarith) (fun k hk => hαS hk)
  refine hR.trans ?_
  have hq0 : ∀ v : Vs, (0 : ℝ) < (B.q v.1 : ℝ) := fun v => by have := q_two hA v.1; positivity
  have hloc : ∀ v : Vs, ∑ j ∈ α.support.image (fun k => k v),
      ‖∫ y, e i v.1 j y * LocalGroupFactor W i v.1 b y ∂W.hμ v.1‖ ^ 2 * (B.q v.1 : ℝ) ^ (-2 * x * s i v.1 j) ≤
      (1 + K * (B.q v.1 : ℝ) ^ (-2 : ℝ)) * Real.exp (nsq (sh (loc v.1 b) x)) := fun v => hK i v.1 b hbM x hx _
  have hnn : ∀ v : Vs, 0 ≤ 1 + K * (B.q v.1 : ℝ) ^ (-2 : ℝ) := by
    intro v
    have h := hK i v.1 b hbM x hx ∅
    rw [Finset.sum_empty] at h
    by_contra hneg; push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.exp_pos (nsq (sh (loc v.1 b) x)))
    linarith
  have hP : ∏ v : Vs, ∑ j ∈ α.support.image (fun k => k v),
      ‖∫ y, e i v.1 j y * LocalGroupFactor W i v.1 b y ∂W.hμ v.1‖ ^ 2 * (B.q v.1 : ℝ) ^ (-2 * x * s i v.1 j) ≤
      Real.exp (|K| * Sq + nsq (sh a x)) := by
    refine (Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hq0 v).le _)) fun v _ => hloc v).trans ?_
    rw [Finset.prod_mul_distrib, Real.exp_add]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun v _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    · calc ∏ v : Vs, (1 + K * (B.q v.1 : ℝ) ^ (-2 : ℝ)) ≤ ∏ v : Vs, Real.exp (|K| * (B.q v.1 : ℝ) ^ (-2 : ℝ)) :=
            Finset.prod_le_prod₀ (fun v _ => hnn v) (fun v _ => by
              have h1 := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (hq0 v).le (-2 : ℝ))
              have h2 := Real.add_one_le_exp (|K| * (B.q v.1 : ℝ) ^ (-2 : ℝ))
              linarith)
        _ = Real.exp (|K| * ∑ v ∈ Vs, (B.q v : ℝ) ^ (-2 : ℝ)) := by
            rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_coe_sort Vs (fun v => |K| * (B.q v : ℝ) ^ (-2 : ℝ))]
        _ ≤ Real.exp (|K| * Sq) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hSq Vs) (abs_nonneg K))
    · rw [← Real.exp_sum, Real.exp_le_exp]
      rw [Finset.sum_coe_sort Vs (fun v => nsq (sh (loc v b) x))]
      exact sum_nsq_loc_le a b hba Ps hb Vs hPs x hs
  have hsq : Real.sqrt (∏ v : Vs, ∑ j ∈ α.support.image (fun k => k v),
      ‖∫ y, e i v.1 j y * LocalGroupFactor W i v.1 b y ∂W.hμ v.1‖ ^ 2 * (B.q v.1 : ℝ) ^ (-2 * x * s i v.1 j)) ≤
      Real.exp (|K| * Sq / 2) * Real.exp (nsq (sh a x) / 2) := by
    rw [← Real.exp_add]
    refine (Real.sqrt_le_sqrt hP).trans (le_of_eq ?_)
    rw [show Real.exp (|K| * Sq + nsq (sh a x)) = Real.exp (|K| * Sq / 2 + nsq (sh a x) / 2) ^ 2 by
      rw [sq, ← Real.exp_add]; ring_nf, Real.sqrt_sq (Real.exp_pos _).le]
  beta_reduce
  calc _ ≤ Real.sqrt (∫ y, ‖∑ k ∈ α.support, α k * E (fun v : Vs => e i v.1) k y‖ ^ 2
          ∂Measure.pi (fun v : Vs => W.hμ v.1)) * l ^ x * (Real.exp (|K| * Sq / 2) * Real.exp (nsq (sh a x) / 2)) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _))
    _ = _ := by ring

end ArtinGaloisProofs.hCS
