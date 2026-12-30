import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.PolynomialLength
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section gen
variable {B : Base} (W : TowerWithFamilies B)

theorem Apm_one_mul_Vf_eq_exp (i : W.Fam) (g : W.K) (b : B.P → ℂ) (hb : Summable fun p => ‖b p‖) (L : ℝ)
    (hx : ∀ p, ‖W.x i p g‖ ≤ L) :
    Apm 1 b * W.NormalizedExponentialFunction i b g = exp (∑' p, b p * (W.tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ))) := by
  unfold Apm TowerWithFamilies.NormalizedExponentialFunction
  rw [← Complex.exp_add]; congr 1
  have hs1 : Summable fun p => mu p * b p / (Real.sqrt (deg p) : ℂ) := by
    refine Summable.of_norm_bounded hb fun p => ?_
    have hmu : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
    have hsq : 1 ≤ ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have : (1 : ℝ) ≤ deg p := by unfold deg; exact_mod_cast p.1.2.2.pos
      exact Real.one_le_sqrt.mpr this
    rw [norm_div, norm_mul]
    calc ‖mu p‖ * ‖b p‖ / ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ ≤ ‖mu p‖ * ‖b p‖ :=
          div_le_self (by positivity) hsq
      _ ≤ ‖b p‖ := by nlinarith [norm_nonneg (b p)]
  have hs2 : Summable fun p => b p * W.x i p g := by
    refine Summable.of_norm_bounded (hb.mul_right L) fun p => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx p) (norm_nonneg _)
  have e : ∀ p, mu p * b p / (Real.sqrt (deg p) : ℂ) + b p * W.x i p g =
      b p * (W.tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ)) := by
    intro p; unfold TowerWithFamilies.x; ring
  simp only [Units.val_one, Int.cast_one, one_mul]
  rw [show ∀ A P X : ℂ, A + P / 2 + (X - P / 2) = A + X by intros; ring, ← hs1.tsum_add hs2]
  exact tsum_congr e

def cutoffWeight (Y : ℝ) (μ : B.P →₀ ℕ) : ℝ := η₀ (Real.log (len μ / Y))

theorem cutoffWeight_nonneg_and_le_one (Y : ℝ) (μ : B.P →₀ ℕ) : 0 ≤ cutoffWeight Y μ ∧ cutoffWeight Y μ ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoffWeight_eq_one (Y : ℝ) (hY : 0 < Y) (μ : B.P →₀ ℕ) (h : (len μ : ℝ) ≤ Y) (h1 : 1 ≤ len μ) : cutoffWeight Y μ = 1 := by
  unfold cutoffWeight η₀; apply Real.smoothTransition.one_of_one_le
  have : Real.log (len μ / Y) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hY).mpr h)
  linarith

theorem cutoffWeight_eq_zero (Y : ℝ) (hY : 0 < Y) (μ : B.P →₀ ℕ) (h : Real.exp 1 * Y < len μ) : cutoffWeight Y μ = 0 := by
  unfold cutoffWeight η₀; apply Real.smoothTransition.zero_of_nonpos
  have h1 : Real.exp 1 < len μ / Y := by rw [lt_div_iff₀ hY]; exact h
  have : 1 < Real.log (len μ / Y) := by
    rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])]; exact h1
  linarith

theorem cut_eval (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (a : B.P → ℂ) (Y : ℝ) (hY : 0 < Y) (g : W.K) :
    cut (QuadraticExpSeries fun p (h : W.K) => W.x i p h) a Y g = weightedMonomialSum W i a (cutoffWeight Y) g := by
  have hMo := ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B.toPlaces hB
  have hfin := (hMo.2.1 (Real.exp 1 * Y)).2
  set S := hfin.toFinset
  have hsupp : ∀ μ ∉ S, cutoffWeight Y μ = 0 := by
    intro μ hμ
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hμ
    exact cutoffWeight_eq_zero Y hY μ hμ
  unfold cut
  rw [finsum_eq_sum_of_support_subset (s := S)]
  · rw [Finset.sum_apply]
    unfold weightedMonomialSum
    rw [tsum_eq_sum (s := S) (fun μ hμ => by rw [hsupp μ hμ]; simp)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, cfn]
    rw [quadraticExpSeries_eval]; unfold cutoffWeight; ring
  · intro μ hμ
    by_contra h
    apply hμ
    have : η₀ (Real.log (len μ / Y)) = 0 := hsupp μ h
    simp [this]

end gen

section gen2
variable {B : Base} (W : TowerWithFamilies B)

theorem summable_of_decay (hB : B.toPlaces.HasBoundedNormMultiplicity) (M s : ℝ) (hs : 1 < s) (a : B.P → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-s)) : Summable fun p => ‖a p‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha ((summable_primeNorm_rpow_neg_of_one_lt hB s hs).mul_left M)

theorem wsum_one_eq_Vf (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (g : W.K) (M s : ℝ) (hs : 2 ≤ s) (hx : ∀ p, ‖W.x i p g‖ ≤ M)
    (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-s)) : weightedMonomialSum W i a (fun _ => 1) g = W.NormalizedExponentialFunction i a g := by
  unfold weightedMonomialSum TowerWithFamilies.NormalizedExponentialFunction
  simp only [Complex.ofReal_one, one_mul]
  exact (hasSum_quadraticExpSeries_exp B.toPlaces hB M s hs (fun p => W.x i p g) a hx ha).2.tsum_eq

theorem eq_weightedMonomialSum_add_one_sub (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (g : W.K) (M s : ℝ) (hs : 2 ≤ s) (hx : ∀ p, ‖W.x i p g‖ ≤ M)
    (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-s)) (ω : (B.P →₀ ℕ) → ℝ) (hω : ∀ μ, 0 ≤ ω μ ∧ ω μ ≤ 1) :
    W.NormalizedExponentialFunction i a g = weightedMonomialSum W i a ω g + weightedMonomialSum W i a (fun μ => 1 - ω μ) g := by
  rw [← wsum_one_eq_Vf W hB i g M s hs hx a ha]
  have hS := (hasSum_quadraticExpSeries_exp B.toPlaces hB M s hs (fun p => W.x i p g) a hx ha).1
  have h1 : Summable fun μ => (ω μ : ℂ) * (mono a μ * cfn W i μ g) := by
    refine Summable.of_norm_bounded hS fun μ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hω μ).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hω μ).2
  have h2 : Summable fun μ => ((1 - ω μ : ℝ) : ℂ) * (mono a μ * cfn W i μ g) := by
    refine Summable.of_norm_bounded hS fun μ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hω μ).2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hω μ).1])
  unfold weightedMonomialSum
  rw [← h1.tsum_add h2]
  refine tsum_congr fun μ => ?_
  push_cast; ring

theorem compactMean_one_eq_integral (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) [IsProbabilityMeasure W.μK]
    (M s : ℝ) (hs : 2 ≤ s) (hx : ∀ p g, ‖W.x i p g‖ ≤ M) (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-s))
    (hmx : ∀ p, a p ≠ 0 → Measurable (W.x i p)) :
    W.placewiseMean i 1 a = ∫ g, W.NormalizedExponentialFunction i a g ∂W.μK := by
  have hMo := ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B.toPlaces hB
  have hsa := summable_of_decay hB M s (by linarith) a ha
  have hsn := summable_primeNorm_rpow_neg_of_one_lt hB s (by linarith)
  have hbd : ∀ p, 0 ≤ M * (nm p : ℝ) ^ (-s) := fun p => (norm_nonneg _).trans (ha p)
  have hpart : ∀ (t : ℕ) p, ‖part 0 t a p‖ ≤ ‖a p‖ := by
    intro t p; unfold part; split_ifs
    · exact le_rfl
    · simp
  have hpart_ev : ∀ p, ∀ᶠ t : ℕ in atTop, part 0 t a p = a p := by
    intro p
    refine (eventually_ge_atTop (nm p)).mono fun t ht => ?_
    unfold part
    rw [if_pos ⟨by exact_mod_cast primeNorm_pos_of_ax hB p, by exact_mod_cast ht⟩]
  have hprb : ∀ (c : B.P → ℂ), (∀ p, ‖c p‖ ≤ ‖a p‖) → ∀ p, ‖c p * c (bar p)‖ ≤ M * (nm p : ℝ) ^ (-s) * M := by
    intro c hc p
    have hn1 : (nm p : ℝ) ^ (-s) ≤ 1 := by
      have : (1 : ℝ) ≤ nm p := by exact_mod_cast primeNorm_pos_of_ax hB p
      exact Real.rpow_le_one_of_one_le_of_nonpos this (by linarith)
    have hnp : 0 < (nm p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by exact_mod_cast primeNorm_pos_of_ax hB p) _
    have hM : 0 ≤ M := by
      by_contra h; have h' := not_le.mp h; have := hbd p; nlinarith
    rw [norm_mul]
    refine mul_le_mul ((hc p).trans (ha p)) ?_ (norm_nonneg _) (hbd p)
    have := (hc (bar p)).trans (ha (bar p)); rw [primeNorm_conjugate_of_ax hB] at this
    exact this.trans (by nlinarith)
  have hlin_t : ∀ (c : B.P → ℂ) g, (∀ p, ‖c p‖ ≤ ‖a p‖) → ‖∑' p, c p * W.x i p g‖ ≤ ∑' p : B.P, ‖a p‖ * M := by
    intro c g hc
    have hs' : Summable fun p => ‖a p‖ * M := hsa.mul_right M
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hs')).trans
      (Summable.tsum_le_tsum (fun p => ?_) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hs') hs')
    all_goals (rw [norm_mul]; exact mul_le_mul (hc p) (hx p g) (norm_nonneg _) (norm_nonneg _))
  have hpr_t : ∀ (c : B.P → ℂ), (∀ p, ‖c p‖ ≤ ‖a p‖) → ‖pr c c‖ ≤ ∑' p : B.P, M * (nm p : ℝ) ^ (-s) * M := by
    intro c hc
    have hs' : Summable fun p => M * (nm p : ℝ) ^ (-s) * M := (hsn.mul_left M).mul_right M
    unfold pr
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hprb c hc) hs')).trans
      (Summable.tsum_le_tsum (hprb c hc) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hprb c hc) hs') hs')
  set Cb := Real.exp (∑' p : B.P, ‖a p‖ * M + (∑' p : B.P, M * (nm p : ℝ) ^ (-s) * M) / 2)
  unfold TowerWithFamilies.placewiseMean
  apply Tendsto.limUnder_eq
  unfold TowerWithFamilies.meanTr
  simp only [Pi.one_apply, one_mul]
  refine tendsto_integral_of_dominated_convergence (fun _ => Cb) (fun t => ?_) (integrable_const _)
    (fun t => Filter.Eventually.of_forall fun g => ?_) (Filter.Eventually.of_forall fun g => ?_)
  ·
    have hfin := (hMo.2.1 (t : ℝ)).1
    have e : W.NormalizedExponentialFunction i (part 0 t a) = fun g =>
        exp (∑ p ∈ hfin.toFinset, part 0 t a p * W.x i p g - pr (part 0 t a) (part 0 t a) / 2) := by
      funext g; unfold TowerWithFamilies.NormalizedExponentialFunction; congr 2
      refine tsum_eq_sum fun p hp => ?_
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
      unfold part; rw [if_neg (fun h => hp h.2)]; simp
    rw [e]
    refine ((Finset.measurable_sum _ fun p _ => ?_).sub_const _).cexp.aestronglyMeasurable
    by_cases h0 : a p = 0
    · have : part 0 t a p = 0 := by unfold part; split_ifs <;> simp [h0]
      simp only [this, zero_mul]; exact measurable_const
    · exact measurable_const.mul (hmx p h0)
  · unfold TowerWithFamilies.NormalizedExponentialFunction
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_))
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    · exact hlin_t _ g (hpart t)
    · exact hpr_t _ (hpart t)
  · unfold TowerWithFamilies.NormalizedExponentialFunction
    refine (Tendsto.sub ?_ (Tendsto.div_const ?_ 2)).cexp
    · refine tendsto_tsum_of_dominated_convergence (bound := fun p => ‖a p‖ * M) (hsa.mul_right M)
        (fun p => ?_) (Filter.Eventually.of_forall fun t p => ?_)
      · exact tendsto_const_nhds.congr' ((hpart_ev p).mono fun t ht => by dsimp only; rw [ht])
      · rw [norm_mul]; exact mul_le_mul (hpart t p) (hx p g) (norm_nonneg _) (norm_nonneg _)
    · unfold pr
      refine tendsto_tsum_of_dominated_convergence (bound := fun p => M * (nm p : ℝ) ^ (-s) * M)
        ((hsn.mul_left M).mul_right M) (fun p => ?_) (Filter.Eventually.of_forall fun t p => hprb _ (hpart t) p)
      exact tendsto_const_nhds.congr' (((hpart_ev p).and (hpart_ev (bar p))).mono fun t ht => by
        dsimp only; rw [ht.1, ht.2])

end gen2

end ArtinGaloisProofs.SpectralSideMean
