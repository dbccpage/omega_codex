import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part10
namespace ComplementsTheory
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilGroupLocal.F
open scoped Real Classical
noncomputable section
namespace IdelicClassFields
namespace Th
attribute [-instance] AdelicPlaces.fintype_realPlace AdelicPlaces.fintype_complexPlace
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem
def NormLogSpaceSplitting : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ × logSpace K where
  toFun u := (nu u, fun w => mult w.1 * (u w - nu u / Module.finrank ℚ K))
  map_add' u v := by ext <;> simp [nu_eq, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c u := by ext <;> simp [nu_eq, mul_left_comm _ c, ← Finset.mul_sum]; ring
lemma normLogSpaceSplitting_injective : Function.Injective (NormLogSpaceSplitting (K := K)) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h0 : nu u = 0 := congrArg Prod.fst hu
  have h1 (w) (hw : w ≠ w₀) : u w = 0 := by
    have : (mult w : ℝ) * (u w - nu u / Module.finrank ℚ K) = 0 := congrFun (congrArg Prod.snd hu) ⟨w, hw⟩
    simpa [h0, mult_ne_zero] using this
  rw [nu_eq, Finset.sum_eq_single w₀ (fun w _ hw => by simp [h1 w hw]) (by simp)] at h0
  ext w; by_cases hw : w = w₀
  · simpa [hw, mult_ne_zero] using h0
  · exact h1 w hw
def AA (K : Type) [Field K] [NumberField K] : (ℝ × logSpace K) ≃L[ℝ] (InfinitePlace K → ℝ) :=
  (LinearMap.linearEquivOfInjective NormLogSpaceSplitting normLogSpaceSplitting_injective (by
    have := Fintype.card_pos (α := InfinitePlace K)
    simp; omega)).symm.toContinuousLinearEquiv
lemma normLogSpaceSplitting_apply_inverse (z) : NormLogSpaceSplitting (AA K z) = z := (AA K).symm_apply_apply z
lemma logNorm_splittingInverse (z) : nu (AA K z) = z.1 := congrArg Prod.fst (normLogSpaceSplitting_apply_inverse z)
def lam (e : K) : logSpace K := fun w => mult w.1 * Real.log (w.1 e)
lemma splittingInverse_logEmbedding_unit (ε : (𝓞 K)ˣ) : AA K (0, lam (ε : K)) = lg (ε : K) := by
  have : nu (lg (ε : K)) = 0 := by rw [nu_eq]; exact sum_mult_mul_log ε
  apply normLogSpaceSplitting_injective; rw [normLogSpaceSplitting_apply_inverse]; ext <;> simp [NormLogSpaceSplitting, this, lam, lg]
lemma splittingInverse_zero_eq_const (τ : ℝ) : AA K (τ, 0) = fun _ => τ / Module.finrank ℚ K := by
  have n : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have : nu (fun _ : InfinitePlace K => τ / Module.finrank ℚ K) = τ := by
    rw [nu_eq, ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq]; field_simp
  apply normLogSpaceSplitting_injective; rw [normLogSpaceSplitting_apply_inverse]; ext <;> simp [NormLogSpaceSplitting, this]
lemma exists_exp_le_exp_splittingInverse (R : ℝ) : ∃ C : ℝ, ∀ τ (h : logSpace K), ‖h‖ ≤ R → ∀ w,
    Real.exp (τ / Module.finrank ℚ K - C) ≤ Real.exp (AA K (τ, h) w) := by
  refine ⟨‖(AA K).toContinuousLinearMap‖ * R, fun τ h hh w => Real.exp_le_exp.2 ?_⟩
  have : AA K (τ, h) = AA K (τ, 0) + AA K (0, h) := by rw [← map_add]; simp
  have h1 := (AA K).toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl (show ‖((0 : ℝ), h)‖ ≤ R by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]; exact hh)
  have h2 := neg_le_of_abs_le ((norm_le_pi_norm (AA K (0, h)) w).trans h1)
  rw [this, splittingInverse_zero_eq_const, Pi.add_apply]; linarith
lemma exists_jacobian_integral_splittingInverse : ∃ J : ℝ, 0 < J ∧ ∀ F : (InfinitePlace K → ℝ) → ℂ, ∫ z, F (AA K z) = J * ∫ u, F u := by
  have : (volume : Measure (ℝ × logSpace K)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨(volume.map (AA K)).addHaarScalarFactor volume, by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, fun F => ?_⟩
  have := (AA K).toHomeomorph.measurableEmbedding.integral_map (μ := volume) F
  have e := Measure.isAddLeftInvariant_eq_smul (volume.map (AA K)) volume
  generalize (volume.map (AA K)).addHaarScalarFactor volume = c at e
  erw [← this, e, integral_smul_nnreal_measure]; rfl
lemma lam_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : lam (a * b) = lam a + lam b := by
  ext w; simp [lam, Real.log_mul (pos_iff.2 ha).ne' (pos_iff.2 hb).ne', mul_add]
lemma lam_inv (a : K) : lam a⁻¹ = -lam a := by ext w; simp [lam]
def UnitFundamentalDomain (K : Type) [Field K] [NumberField K] : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)
def ind (h : logSpace K) : ℝ := (UnitFundamentalDomain K).indicator 1 h
def wK (K : Type) [Field K] [NumberField K] : ℝ := ∑' ε : (𝓞 K)ˣ, (torsion K : Set (𝓞 K)ˣ).indicator 1 ε
lemma summable_indicator_torsion_units : Summable fun ε : (𝓞 K)ˣ => (torsion K : Set (𝓞 K)ˣ).indicator (1 : (𝓞 K)ˣ → ℝ) ε :=
  summable_of_hasFiniteSupport ((show (torsion K : Set (𝓞 K)ˣ).Finite from (inferInstance : Finite (torsion K))).subset support_indicator_subset)
lemma torsionUnitCount_pos : 0 < wK K := summable_indicator_torsion_units.tsum_pos (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) 1 (by simp)
lemma hasSum_indicator_sub_logEmbedding_units (h : logSpace K) : HasSum (fun ε : (𝓞 K)ˣ => ind (h - lam (ε : K))) (wK K) := by
  set B := (basisUnitLattice K).ofZLatticeBasis ℝ _
  have sp : Submodule.span ℤ (range B) = unitLattice K := Module.Basis.ofZLatticeBasis_span ..
  obtain ⟨⟨l, hl⟩, h1, h2⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain B h
  obtain ⟨ε, -, hε⟩ := sp ▸ neg_mem hl
  have hε : lam ((ε.toMul : (𝓞 K)ˣ) : K) = -l := hε
  rw [← (Equiv.mulLeft ε.toMul).hasSum_iff]
  refine (summable_indicator_torsion_units (K := K)).hasSum.congr_fun fun η => ?_
  have m : -lam (η : K) + l ∈ Submodule.span ℤ (range B) :=
    add_mem (neg_mem (sp ▸ ⟨Additive.ofMul η, trivial, rfl⟩)) hl
  have : h - lam ((ε.toMul * η : (𝓞 K)ˣ) : K) ∈ UnitFundamentalDomain K ↔ η ∈ torsion K := by
    rw [coe_mul, lam_mul (coe_ne_zero _) (coe_ne_zero _), hε, ← logEmbedding_eq_zero_iff]
    change _ ↔ lam (η : K) = 0
    refine ⟨fun H => ?_, fun H => ?_⟩
    · have := congrArg Subtype.val (h2 ⟨_, m⟩ (by
        change -lam (η : K) + l + h ∈ UnitFundamentalDomain K; rwa [show -lam (η : K) + l + h = h - (-l + lam (η : K)) by abel]))
      simpa using this
    · rw [H]; rw [show h - (-l + 0) = l + h by abel]; exact h1
  simp only [Function.comp, Equiv.coe_mulLeft, ind, indicator, this, SetLike.mem_coe, Pi.one_apply]
lemma hasSum_units_indicator (h : logSpace K) : HasSum (fun e : GlobalUnitGroup K => ind (h - lam ((e : Kˣ) : K))) (wK K) := by
  exact (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 K) K).toMonoidHom)
    (Units.map_injective RingOfIntegers.coe_injective)).toEquiv.hasSum_iff.1 (hasSum_indicator_sub_logEmbedding_units h)
def qe {G : Type} [Group G] (s : Subgroup G) : (G ⧸ s) × s ≃ G := Equiv.ofBijective (fun z => z.1.out * z.2) ⟨by
  rintro ⟨q, a⟩ ⟨q', a'⟩ e
  have := congrArg (QuotientGroup.mk (s := s)) e
  simp only [QuotientGroup.mk_mul_of_mem _ (Subtype.prop _), QuotientGroup.out_eq'] at this
  subst this; exact Prod.ext rfl (Subtype.ext (mul_left_cancel e)), fun g =>
  ⟨(g, ⟨(g : G ⧸ s).out⁻¹ * g, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩), by simp⟩⟩
def IsUnitPartitionWeight (V : Subgroup Kˣ) (β : logSpace K → ℝ) : Prop := Measurable β ∧ (∃ M, ∀ h, |β h| ≤ M) ∧
  (∃ R, ∀ h, β h ≠ 0 → ‖h‖ ≤ R) ∧ ∀ h, HasSum (fun e : V => β (h - lam ((e : Kˣ) : K))) (wK K)
lemma IsUnitPartitionWeight.neg {V : Subgroup Kˣ} {β} (H : IsUnitPartitionWeight V β) : IsUnitPartitionWeight V fun h => β (-h) := by
  obtain ⟨h1, ⟨M, h2⟩, ⟨R, h3⟩, h4⟩ := H
  refine ⟨h1.comp measurable_neg, ⟨M, fun _ => h2 _⟩, ⟨R, fun h hh => norm_neg h ▸ h3 _ hh⟩, fun h => ?_⟩
  rw [← (Equiv.inv V).hasSum_iff]
  refine (h4 (-h)).congr_fun fun e => ?_
  simp [lam_inv]; congr 1; abel
lemma IsUnitPartitionWeight.int {V : Subgroup Kˣ} {β} (H : IsUnitPartitionWeight V β) : Integrable β := by
  obtain ⟨h1, ⟨M, h2⟩, ⟨R, h3⟩, -⟩ := H
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 R) fun h hh => by
    simpa using h3 h hh).1 (Measure.integrableOn_of_bounded (M := M) (isCompact_closedBall _ _).measure_lt_top.ne
      h1.aestronglyMeasurable (.of_forall h2))
lemma vol_pos : volume.real (UnitFundamentalDomain K) ≠ 0 := (measureReal_ne_zero_iff
  (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne).2 (ZSpan.measure_fundamentalDomain_ne_zero _)
theorem exists_Wt {V : Subgroup Kˣ} (hV : V ≤ GlobalUnitGroup K) (h0 : V.relIndex (GlobalUnitGroup K) ≠ 0) :
    ∃ β, IsUnitPartitionWeight V β ∧ ∫ h, β h = V.relIndex (GlobalUnitGroup K) * volume.real (UnitFundamentalDomain K) := by
  have := Subgroup.fintypeOfIndexNeZero h0
  let l : GlobalUnitGroup K ⧸ V.subgroupOf (GlobalUnitGroup K) → logSpace K := fun q => lam (((q.out : GlobalUnitGroup K) : Kˣ) : K)
  have mF : MeasurableSet (UnitFundamentalDomain K) := ZSpan.fundamentalDomain_measurableSet _
  have mi : Measurable (ind (K := K)) := measurable_one.indicator mF
  obtain ⟨R, hR⟩ := (show Bornology.IsBounded (UnitFundamentalDomain K) from ZSpan.fundamentalDomain_isBounded _).exists_norm_le
  obtain ⟨R', hR'⟩ := (finite_range l).isBounded.exists_norm_le
  refine ⟨fun h => ∑ q, ind (h - l q), ⟨by fun_prop, ⟨∑ q, 1, fun h => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q _ => ?_)⟩, ⟨R + R', fun h hh => ?_⟩, fun h => ?_⟩, ?_⟩
  · unfold ind; by_cases H : h - l q ∈ UnitFundamentalDomain K <;> simp [H]
  · obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    have := norm_add_le (h - l q) (l q)
    rw [sub_add_cancel] at this
    linarith [hR _ (mem_of_indicator_ne_zero hq), hR' _ ⟨q, rfl⟩]
  · have := ((Equiv.prodComm _ _).trans (qe (V.subgroupOf (GlobalUnitGroup K)))).hasSum_iff.2 (hasSum_units_indicator h)
    rw [← (Subgroup.subgroupOfEquivOfLe hV).toEquiv.hasSum_iff]
    refine this.prod_fiberwise fun e => (hasSum_fintype _).congr_fun fun q => ?_
    change ind (h - lam ((_ * _ : Kˣ) : K)) = _
    rw [Units.val_mul, lam_mul (Units.ne_zero _) (Units.ne_zero _), add_comm, ← sub_sub]; rfl
  · rw [integral_finsetSum _ fun q _ => Integrable.comp_sub_right (f := ind) ((integrable_indicator_iff mF).2
      (integrableOn_const (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne)) _]
    simp only [integral_sub_right_eq_self, ind]
    rw [integral_indicator_one mF]; simp [Subgroup.relIndex, Subgroup.index]
end Th
end IdelicClassFields
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilGroupLocal.F
open scoped Real Classical
noncomputable section
namespace IdelicClassFields
namespace Th
attribute [-instance] AdelicPlaces.fintype_realPlace AdelicPlaces.fintype_complexPlace
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ}
def thetaNonzero (p : Finset (RealInfinitePlace K)) (Φ : K → ℂ) (u : InfinitePlace K → ℝ) : ℂ := th p Φ u - Φ 0 * if p = ∅ then 1 else 0
lemma hasSum_thetaNonzero (h : Good Φ) (p u) : HasSum (fun x : Kˣ => Φ x * GG p u (mixedEmbedding K x)) (thetaNonzero p Φ u) := by
  have := hasSum_ite_sub_hasSum (h.summable_mul_gaussian_mixedEmbedding p u).hasSum 0
  rw [map_zero, G_zero, ← Units.val_injective.hasSum_iff (fun x hx => if_pos (by
    by_contra h; exact hx ⟨Units.mk0 x h, rfl⟩))] at this
  exact this.congr_fun fun x => (if_neg x.ne_zero).symm
lemma continuous_thetaNonzero (h : Good Φ) (p) : Continuous (thetaNonzero p Φ) := by
  refine Continuous.sub (continuous_iff_continuousAt.2 fun u => ?_) continuous_const
  refine (continuousOn_tsum (s := Metric.ball 0 (‖u‖ + 1)) (fun x => (continuous_const.mul
    ((G_cont p).comp₂ continuous_id continuous_const)).continuousOn) (h.summable_norm_mul_exp_neg_sq_mixedEmbedding (Real.exp_pos (-(‖u‖ + 1))))
    fun x v hv => ?_).continuousAt (Metric.isOpen_ball.mem_nhds (by simp))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact G_le p (Real.exp_pos _).le (fun w => (Real.exp_le_exp.2 (neg_le_neg (mem_ball_zero_iff.1 hv).le)).trans
    (exp_norm v w)) _
lemma term_le (h : Good Φ) (H : IsUnitPartitionWeight V β) (p) {σ : ℝ} (hσ : 1 < σ) : ∃ ρ : Kˣ → ℝ, Summable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
    ∀ (x : Kˣ) z, ‖β z.2 * (Φ x * GG p (AA K z) (mixedEmbedding K x))‖ ≤ ρ x * (Real.exp (-σ * z.1) * |β z.2|) := by
  have n : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  obtain ⟨ρ, h1, h2, h3⟩ := h.rho (b := Module.finrank ℚ K * σ) (by nlinarith)
  obtain ⟨R, hR⟩ := H.2.2.1
  obtain ⟨C, hC⟩ := exists_exp_le_exp_splittingInverse (K := K) R
  refine ⟨fun x => ρ x * Real.exp (Module.finrank ℚ K * σ * C), (h1.comp_injective Units.val_injective).mul_right _,
    fun x => mul_nonneg (h2 _) (Real.exp_pos _).le, fun x z => ?_⟩
  by_cases b0 : β z.2 = 0
  · simp [b0]
  have := h3 x x.ne_zero _ (Real.exp_pos (z.1 / Module.finrank ℚ K - C))
  rw [← Real.exp_mul, show (z.1 / Module.finrank ℚ K - C) * -(Module.finrank ℚ K * σ) =
    Module.finrank ℚ K * σ * C + -σ * z.1 by field_simp; ring, Real.exp_add] at this
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_comm, ← mul_assoc, mul_assoc (ρ x)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ this) (abs_nonneg _)
  gcongr; exact G_le p (Real.exp_pos _).le (hC _ _ (hR _ b0)) _
lemma exists_norm_weight_mul_thetaNonzero_le (h : Good Φ) (H : IsUnitPartitionWeight V β) (p) {σ : ℝ} (hσ : 1 < σ) : ∃ C, 0 ≤ C ∧
    ∀ z, ‖β z.2 * thetaNonzero p Φ (AA K z)‖ ≤ C * (Real.exp (-σ * z.1) * |β z.2|) := by
  obtain ⟨ρ, h1, h2, h3⟩ := term_le h H p hσ
  exact ⟨∑' x, ρ x, tsum_nonneg h2, fun z => ((hasSum_thetaNonzero h p _).mul_left _).norm_le_of_bounded
    (h1.hasSum.mul_right _) fun x => h3 x z⟩
def AveragedThetaNonzero (p : Finset (RealInfinitePlace K)) (Φ : K → ℂ) (β : logSpace K → ℝ) (τ : ℝ) : ℂ := ∫ h, β h * thetaNonzero p Φ (AA K (τ, h))
lemma meas_aux (h : Good Φ) (H : IsUnitPartitionWeight V β) (p) (τ : ℝ) :
    AEStronglyMeasurable (fun h => β h * thetaNonzero p Φ (AA K (τ, h))) volume :=
  ((measurable_ofReal.comp H.1).mul ((continuous_thetaNonzero h p).comp (by fun_prop)).measurable).aestronglyMeasurable
lemma integrable_weight_mul_thetaNonzero (h : Good Φ) (H : IsUnitPartitionWeight V β) (p) (τ : ℝ) : Integrable fun h => β h * thetaNonzero p Φ (AA K (τ, h)) := by
  obtain ⟨C, -, hC⟩ := exists_norm_weight_mul_thetaNonzero_le h H p one_lt_two
  exact ((H.int.abs.const_mul (Real.exp (-2 * τ))).const_mul C).mono' (meas_aux h H p τ) (.of_forall fun h => hC (τ, h))
lemma continuous_averagedThetaNonzero (h : Good Φ) (H : IsUnitPartitionWeight V β) (p) : Continuous (AveragedThetaNonzero p Φ β) := by
  obtain ⟨C, C0, hC⟩ := exists_norm_weight_mul_thetaNonzero_le h H p one_lt_two
  refine continuous_iff_continuousAt.2 fun τ => continuousAt_of_dominated (.of_forall (meas_aux h H p)) ?_
    ((H.int.abs.const_mul (Real.exp (-2 * (τ - 1)))).const_mul C) (.of_forall fun a =>
      (continuous_const.mul ((continuous_thetaNonzero h p).comp (by fun_prop))).continuousAt)
  filter_upwards [Ioi_mem_nhds (sub_one_lt τ)] with t ht
  refine .of_forall fun a => (hC (t, a)).trans ?_
  have : τ - 1 < t := ht
  gcongr C * (Real.exp ?_ * _); linarith
lemma averagedThetaNonzero_log_isBigO_rpow (h : Good Φ) (H : IsUnitPartitionWeight V β) (p) (r : ℝ) : (fun x => AveragedThetaNonzero p Φ β (Real.log x)) =O[atTop] (· ^ r) := by
  obtain ⟨C, C0, hC⟩ := exists_norm_weight_mul_thetaNonzero_le h H p (lt_max_of_lt_left one_lt_two : 1 < max 2 (-r))
  refine .of_bound (C * ∫ h, |β h|) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  refine (norm_integral_le_of_norm_le ((H.int.abs.const_mul (Real.exp (-max 2 (-r) * Real.log x))).const_mul C)
    (.of_forall fun h => hC (Real.log x, h))).trans ?_
  rw [integral_const_mul, integral_const_mul, mul_comm (Real.exp _), ← mul_assoc, Real.norm_of_nonneg (by positivity),
    Real.rpow_def_of_pos (by linarith), mul_comm _ r]
  have : 0 ≤ ∫ h, |β h| := integral_nonneg fun _ => abs_nonneg _
  have := Real.log_nonneg hx
  gcongr; linarith [le_max_right 2 (-r)]
lemma int_abs {δ : ℝ} (hδ : 0 < δ) : Integrable fun τ : ℝ => Real.exp (-δ * |τ|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ((integrableOn_exp_mul_Iic hδ 0).congr_fun (fun x hx => ?_) measurableSet_Iic)
    ((exp_neg_integrableOn_Ioi 0 hδ).congr_fun (fun x hx => ?_) measurableSet_Ioi)
  · simp [abs_of_nonpos (mem_Iic.1 hx)]
  · simp [abs_of_pos (mem_Ioi.1 hx)]
set_option maxHeartbeats 800000 in
theorem unfold (h : Good Φ) (H : IsUnitPartitionWeight V β) (p) (hV : V ≤ GlobalUnitGroup K) (hi : ∀ e ∈ V, ∀ x, Φ (e * x) * sgn p (e : K) = Φ x)
    {J : ℝ} (hJ : ∀ F : (InfinitePlace K → ℝ) → ℂ, ∫ z, F (AA K z) = J * ∫ u, F u) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun q => wK K * J * c0 K * Gam p s * UnitCosetDirichletTerm V p Φ s q) (∫ τ : ℝ, cexp (s * τ) * AveragedThetaNonzero p Φ β τ) := by
  have : Countable Kˣ := Units.val_injective.countable
  have : (volume : Measure (ℝ × logSpace K)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set δ := (s.re - 1) / 2 with hδ
  have δ0 : 0 < δ := by linarith
  obtain ⟨ρ1, a1, b1, c1⟩ := term_le h H p (σ := s.re - δ) (by linarith)
  obtain ⟨ρ2, a2, b2, c2⟩ := term_le h H p (σ := s.re + δ) (by linarith)
  let B : ℝ × logSpace K → ℝ := fun z => Real.exp (-δ * |z.1|) * |β z.2|
  have Bi : Integrable B := (int_abs δ0).mul_prod H.int.abs
  let T : Kˣ → ℝ × logSpace K → ℂ := fun x z => cexp (s * z.1) * (β z.2 * (Φ x * GG p (AA K z) (mixedEmbedding K x)))
  have Tb (x z) : ‖T x z‖ ≤ (ρ1 x + ρ2 x) * B z := by
    have := b1 x; have := b2 x
    simp only [T, B]; rw [norm_mul, norm_exp, re_mul_ofReal]
    rcases le_total 0 z.1 with hz | hz
    · refine (mul_le_mul_of_nonneg_left (c2 x z) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, abs_of_nonneg hz,
        show s.re * z.1 + -(s.re + δ) * z.1 = -δ * z.1 by ring]
      gcongr; linarith
    · refine (mul_le_mul_of_nonneg_left (c1 x z) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, abs_of_nonpos hz,
        show s.re * z.1 + -(s.re - δ) * z.1 = -δ * -z.1 by ring]
      gcongr; linarith
  have mb : Measurable fun z : ℝ × logSpace K => (β z.2 : ℂ) := measurable_ofReal.comp (H.1.comp measurable_snd)
  have me : Measurable fun z : ℝ × logSpace K => cexp (s * z.1) := by fun_prop
  have Tm (x) : AEStronglyMeasurable (T x) volume := (me.mul (mb.mul (continuous_const.mul
    ((G_cont p).comp₂ (AA K).continuous continuous_const)).measurable)).aestronglyMeasurable
  have Ti (x) : Integrable (T x) := (Bi.const_mul _).mono' (Tm x) (.of_forall (Tb x))
  have Ts (z : ℝ × logSpace K) : HasSum (fun x => T x z) (cexp (s * z.1) * (β z.2 * thetaNonzero p Φ (AA K z))) :=
    ((hasSum_thetaNonzero h p _).mul_left _).mul_left _
  have a := a1.add a2
  have S := hasSum_integral_of_dominated_convergence (fun x z => (ρ1 x + ρ2 x) * B z) Tm (fun x => .of_forall (Tb x))
    (.of_forall fun z => a.mul_right _) (by simp only [tsum_mul_right]; exact Bi.const_mul _) (.of_forall Ts)
  have Si : Integrable fun z : ℝ × logSpace K => cexp (s * z.1) * (β z.2 * thetaNonzero p Φ (AA K z)) :=
    (Bi.const_mul _).mono' (me.mul (mb.mul ((continuous_thetaNonzero h p).comp (AA K).continuous).measurable)).aestronglyMeasurable
      (.of_forall fun z => (Ts z).norm_le_of_bounded (a.hasSum.mul_right _) fun x => Tb x z)
  rw [Measure.volume_eq_prod, integral_prod _ Si, ← Measure.volume_eq_prod] at S
  simp only [integral_const_mul] at S
  refine ((qe V).hasSum_iff.2 S).prod_fiberwise fun q => ?_
  let φ : ℝ × logSpace K → ℂ := fun z => Φ (q.out : Kˣ) * (GG p (AA K z) (mixedEmbedding K (q.out : Kˣ)) * cexp (s * nu (AA K z)))
  let U : V → ℝ × logSpace K → ℂ := fun e z => β (z.2 - lam ((e : Kˣ) : K)) * φ z
  have TU (e : V) (z) : U e z = T (qe V (q, e)) (z - (0, lam ((e : Kˣ) : K))) := by
    obtain ⟨e, he⟩ := e
    have := hi e he (q.out : Kˣ)
    obtain ⟨ε, rfl⟩ := hV he
    have e1 : AA K (0, lam ((Units.map (algebraMap (𝓞 K) K).toMonoidHom ε : Kˣ) : K)) = lg _ := splittingInverse_logEmbedding_unit ε
    change _ = T (q.out * _) _
    simp only [T, U, φ, Units.val_mul, mul_comm (q.out : Kˣ).1, map_mul, G_unit p _ (Units.ne_zero _), map_sub, e1,
      logNorm_splittingInverse, Prod.fst_sub, Prod.snd_sub, sub_zero]
    erw [sub_add_cancel]
    rw [← this]; ring
  have Ui (e) : Integrable (U e) := by rw [funext (TU e)]; exact (Ti _).comp_sub_right _
  have := hasSum_integral_of_summable_integral_norm Ui (by
    have e (x c) : ∫ z, ‖T x (z - c)‖ = ∫ z, ‖T x z‖ := integral_sub_right_eq_self (fun z => ‖T x z‖) c
    simp only [TU, e]
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun e => ?_)
      ((a.comp_injective ((qe V).injective.comp (Prod.mk_right_injective q))).mul_right (∫ z, B z))
    rw [← integral_const_mul]
    exact integral_mono (Ti _).norm (Bi.const_mul _) (Tb _))
  have e2 (z) : ∑' e, U e z = wK K * φ z := ((hasSum_ofReal.2 (H.2.2.2 z.2)).mul_right (φ z)).tsum_eq
  simp only [e2] at this
  simp only [TU, integral_sub_right_eq_self, φ, integral_const_mul] at this
  rw [hJ fun u => GG p u (mixedEmbedding K (q.out : Kˣ)) * cexp (s * nu u), G_gam p (Units.ne_zero _) (by linarith)] at this
  convert this using 1
  · rfl
  · rw [UnitCosetDirichletTerm]; ring
end Th
end IdelicClassFields
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilGroupLocal.F
open scoped Real Classical
noncomputable section
namespace IdelicClassFields
namespace Th
attribute [-instance] AdelicPlaces.fintype_realPlace AdelicPlaces.fintype_complexPlace
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ}
def F0 (p : Finset (RealInfinitePlace K)) (Φ : K → ℂ) (β : logSpace K → ℝ) : ℂ := (∫ h, β h : ℝ) * (Φ 0 * if p = ∅ then 1 else 0)
def AveragedTheta (p : Finset (RealInfinitePlace K)) (Φ : K → ℂ) (β : logSpace K → ℝ) (r : ℝ) : ℂ := AveragedThetaNonzero p Φ β (Real.log r) + F0 p Φ β
lemma averagedTheta_eq_integral (h : Good Φ) (H : IsUnitPartitionWeight V β) (p r) : AveragedTheta p Φ β r = ∫ h, β h * th p Φ (AA K (Real.log r, h)) := by
  rw [AveragedTheta, F0, AveragedThetaNonzero, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add (integrable_weight_mul_thetaNonzero h H p _) (by exact H.int.ofReal.mul_const _)]
  congr 1; ext a; simp only [thetaNonzero]; change _ + (β a : ℂ) * _ = _; ring
lemma locallyIntegrableOn_averagedTheta (h : Good Φ) (H : IsUnitPartitionWeight V β) (p) : LocallyIntegrableOn (AveragedTheta p Φ β) (Ioi 0) :=
  ContinuousOn.locallyIntegrableOn (((continuous_averagedThetaNonzero h H p).comp_continuousOn
    (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)).add continuousOn_const) measurableSet_Ioi
def pair {N : ℕ} (h : Lev N Φ) (H : IsUnitPartitionWeight V β) (p : Finset (RealInfinitePlace K)) : WeakFEPair ℂ where
  f := AveragedTheta p Φ β
  g := AveragedTheta p (FT N Φ) fun h => β (-h)
  k := 1
  ε := I ^ p.card
  f₀ := F0 p Φ β
  g₀ := F0 p (FT N Φ) fun h => β (-h)
  hf_int := locallyIntegrableOn_averagedTheta (ThetaLevel₂.good h) H p
  hg_int := locallyIntegrableOn_averagedTheta (ThetaLevel₂.good_fourierTransform h) H.neg p
  hk := one_pos
  hε := pow_ne_zero _ I_ne_zero
  h_feq x hx := by
    rw [averagedTheta_eq_integral (ThetaLevel₂.good h) H, averagedTheta_eq_integral (ThetaLevel₂.good_fourierTransform h) H.neg, smul_eq_mul, ← integral_const_mul, ← integral_neg_eq_self]
    congr 1; ext a
    rw [theta_functional_equation_fourier h, logNorm_splittingInverse, ← map_neg, one_div, Real.log_inv, Prod.neg_mk, neg_neg, neg_neg, Real.exp_log hx, Real.rpow_one]
    ring
  hf_top r := by simpa [AveragedTheta] using averagedThetaNonzero_log_isBigO_rpow (ThetaLevel₂.good h) H p r
  hg_top r := by simpa [AveragedTheta] using averagedThetaNonzero_log_isBigO_rpow (ThetaLevel₂.good_fourierTransform h) H.neg p r
def ent (P : WeakFEPair ℂ) (s : ℂ) : ℂ := s * (1 - s) * P.Λ₀ s - (1 - s) * P.f₀ - s * P.ε * P.g₀
lemma ent_diff (P : WeakFEPair ℂ) : Differentiable ℂ (ent P) := by
  have := P.differentiable_Λ₀
  unfold ent; fun_prop
lemma ent_eq (P : WeakFEPair ℂ) (hk : P.k = 1) {G : ℝ → ℂ} (hG : ∀ r, P.f r - P.f₀ = G (Real.log r)) {s : ℂ}
    (hs : 1 < s.re) : ent P s = s * (1 - s) * ∫ τ : ℝ, cexp (s * τ) * G τ := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have s1 : 1 - s ≠ 0 := by rw [sub_ne_zero]; rintro rfl; simp at hs
  have : P.Λ s = ∫ τ : ℝ, cexp (s * τ) * G τ := by
    rw [← (P.hasMellin (by rwa [hk])).2, mellin, int_exp]
    congr 1; ext τ
    rw [hG, Real.log_exp, smul_eq_mul, ← mul_assoc, cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos τ).ne'),
      ← ofReal_log (Real.exp_pos τ).le, Real.log_exp, ofReal_exp, ← Complex.exp_add]
    congr 2; ring
  rw [← this, ent, P.Λ₀_eq, hk]; simp only [smul_eq_mul, ofReal_one]; field_simp; ring
lemma weakFEPair_entire_functional_equation (P : WeakFEPair ℂ) (hk : P.k = 1) (s : ℂ) : ent P s = P.ε * ent P.symm (1 - s) := by
  have := P.functional_equation₀ (1 - s)
  rw [hk, ofReal_one, sub_sub_cancel, smul_eq_mul] at this
  have e := P.hε
  rw [ent, ent, this]; simp only [WeakFEPair.symm]; field_simp; ring
lemma Gam_ne (p : Finset (RealInfinitePlace K)) {s : ℂ} (hs : 0 < s.re) : Gam p s ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun w _ => Gammaℝ_ne_zero_of_re_pos ?_)
  · rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs) (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  · split_ifs <;> simp <;> linarith
end Th
end IdelicClassFields
namespace IdelicClassFields
open Th in
theorem theta : T.Theta := by
  intro K _ _
  obtain ⟨J, J0, hJ⟩ := exists_jacobian_integral_splittingInverse (K := K)
  set κ : ℂ := wK K * J * c0 K with hκ
  have κ0 : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by exact_mod_cast torsionUnitCount_pos.ne') (by exact_mod_cast J0.ne')) c0_ne
  refine ⟨-(volume.real (UnitFundamentalDomain K) : ℝ) / κ, div_ne_zero (neg_ne_zero.2 (by exact_mod_cast vol_pos)) κ0,
    fun N Φ p V h hV h0 hi => ?_⟩
  obtain ⟨β, H, hβ⟩ := exists_Wt hV h0
  have hi' : ∀ e ∈ V, ∀ x, FT N Φ (e * x) * sgn p (e : K) = FT N Φ x := fun e he => by
    have := hi e he
    obtain ⟨ε, rfl⟩ := hV he
    exact finiteFourier_unit_mul_sign_invariant h p ε this
  have key {Ψ : K → ℂ} {γ} (g : Good Ψ) (Hγ : IsUnitPartitionWeight V γ) (i : ∀ e ∈ V, ∀ x, Ψ (e * x) * sgn p (e : K) = Ψ x) {s : ℂ} (hs : 1 < s.re) :
      Summable (UnitCosetDirichletTerm V p Ψ s) ∧ s * (1 - s) * (∫ τ : ℝ, cexp (s * τ) * AveragedThetaNonzero p Ψ γ τ) / κ =
        s * (1 - s) * Gam p s * ∑' q, UnitCosetDirichletTerm V p Ψ s q := by
    have := unfold g Hγ p hV i hJ hs
    refine ⟨(summable_mul_left_iff (mul_ne_zero κ0 (Gam_ne p (by linarith)))).1 this.summable, ?_⟩
    rw [← this.tsum_eq, tsum_mul_left, ← hκ]; field_simp
  refine ⟨fun s => ent (pair h H p) s / κ, fun s => ent (pair h H p).symm s / κ, (ent_diff _).div_const _,
    (ent_diff _).div_const _, fun s hs => ?_, fun s => ?_, ?_⟩
  · obtain ⟨a, b⟩ := key (ThetaLevel₂.good h) H hi hs
    obtain ⟨c, d⟩ := key (ThetaLevel₂.good_fourierTransform h) H.neg hi' hs
    refine ⟨a, c, ?_, ?_⟩
    · rw [← b, ← ent_eq (pair h H p) rfl (fun r => add_sub_cancel_right _ _) hs]
    · rw [← d, ← ent_eq (pair h H p).symm rfl (fun r => add_sub_cancel_right _ _) hs]
  · simp only [weakFEPair_entire_functional_equation (pair h H p) rfl s, mul_div_assoc]; rfl
  · simp only [ent, pair, F0, integral_neg_eq_self, hβ]
    split_ifs with hp
    · simp [hp]; ring
    · simp
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 IsDedekindDomain NumberField WithZero Filter MeasureTheory
noncomputable section
namespace WeilGroupLocal
namespace F
variable {x y : Pt}
local instance instBorelSpaceLocalField (x : Pt) : BorelSpace x.K := ⟨rfl⟩
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.WeilGroupLocal.F.instBorelSpaceLocalField
lemma psi_std (x : Pt) : Std (psi x) := Classical.epsilon_spec (p := IsStd x) (exists_std x.v)
lemma psi_tr (h : x.FieldWithPlaceLe y) (b : y.K) : psi y b = psi x (x.tr y b) := by
  let w : PlacesAboveAlong (inc h.1) x.v := ⟨y.v, mem_placesAboveAlong_iff.2 (liesOver_of_le h)⟩
  rw [(psi_std y).uniq ((psi_std x).tr w), tr_eq h.1 (isCompletionExtension_placesAboveAlong w)]; rfl
lemma exists_haar (x : Pt) {c : ℝ} (hc : 0 < c) : ∃ dx : Measure x.K, dx.IsAddHaarMeasure ∧ dx.real x.O = c := by
  let K₀ : TopologicalSpace.PositiveCompacts x.K :=
    ⟨⟨x.O, compact_O x.v⟩, ⟨0, mem_interior_iff_mem_nhds.2 ((open_le x.v 0).mem_nhds (by simp))⟩⟩
  refine ⟨ENNReal.ofReal c • Measure.addHaarMeasure K₀, Measure.IsAddHaarMeasure.smul _ (by simpa)
    ENNReal.ofReal_ne_top, ?_⟩
  rw [measureReal_def, Measure.smul_apply, show x.O = K₀ from rfl, Measure.addHaarMeasure_self]
  simp [hc.le]
lemma trivial_on_ball_iff_le_conductor (x : Pt) {ψ} (h : GoodPsi x ψ) (n : ℤ) :
    (∀ y : x.K, Valued.v y ≤ exp n → ψ y = 1) ↔ n ≤ nPsi x ψ := sSup_iff h.1 h.2 n
lemma psi_good (x : Pt) : GoodPsi x (psi x) := ⟨cont_of_triv (n := 0) (psi_std x).1, (psi_std x).ne⟩
end F
end WeilGroupLocal
namespace WeilGroupLocal
theorem psi' : T.Psi where
  std x := ⟨⟨_, F.psi_std x, fun _ h => F.Std.uniq h (F.psi_std x)⟩, F.psi_good x⟩
  tr _ _ := F.psi_tr
  sd x _ _ := Classical.epsilon_spec (F.exists_haar x (Real.rpow_pos_of_pos
    (Nat.cast_pos.2 (zero_lt_one.trans (one_lt_residueCard₅ _ _))) _))
  conductorPsi x _ := F.trivial_on_ball_iff_le_conductor x
  ae k _ := by
    obtain ⟨N, h0, hN⟩ := F.std_bd (K := k)
    filter_upwards [F.val_one_ae (N := (N : k)) (by simpa using h0)] with v hv
    have g := F.psi_good (ptV k v)
    refine le_antisymm (not_lt.1 fun l => ?_) ((F.trivial_on_ball_iff_le_conductor _ g 0).1 (F.psi_std _).1)
    have := hN v _ 1 (F.psi_std (ptV k v)) one_pos ((F.trivial_on_ball_iff_le_conductor _ g 1).2 l)
    rw [hv, one_mul, ← exp_zero, exp_le_exp] at this
    omega
end WeilGroupLocal
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace IdelicClassFields
namespace H
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K}
lemma q_eq (x : Pt) : x.q = Ideal.absNorm x.v.asIdeal := by
  rw [Pt.q, ClassFieldAuxiliary.qq, x.ov, Ideal.absNorm_apply, Submodule.cardQuot_apply]
lemma residueCard_cast_eq_qv (x : Pt) : (x.q : ℝ) = TA.residueCardReal x.v := by rw [q_eq]; rfl
lemma q_pos (x : Pt) : (0 : ℝ) < x.q := residueCard_cast_eq_qv x ▸ TA.residueCard_pos _
lemma q_ne (x : Pt) : (x.q : ℂ) ≠ 0 := by exact_mod_cast (q_pos x).ne'
lemma le_exp_iff {a : x.K} (h : a ≠ 0) {m : ℤ} : Valued.v a ≤ exp m ↔ log (Valued.v a) ≤ m := by
  conv_lhs => rw [← exp_log ((Valuation.ne_zero_iff Valued.v).2 h), exp_le_exp]
lemma ex_val (x : Pt) (m : ℤ) : ∃ a : x.Kˣ, Valued.v (a : x.K) = exp m := by
  obtain ⟨π, h⟩ := ex_pi x.v
  exact ⟨π ^ (-m), by rw [valued_eq_exp_neg_ord, localOrd_zpow, h]; simp⟩
lemma mul_le_exp {a b : x.K} {m n k : ℤ} (ha : Valued.v a ≤ exp m) (hb : Valued.v b ≤ exp n) (h : m + n ≤ k) :
    Valued.v (a * b) ≤ exp k := by
  rw [map_mul]; exact (mul_le_mul' ha hb).trans (by rw [← exp_add, exp_le_exp]; exact h)
lemma mul_le_iff {a b : x.K} {m n : ℤ} (ha : Valued.v a = exp m) :
    Valued.v (a * b) ≤ exp n ↔ Valued.v b ≤ exp (n - m) := by
  rw [map_mul, ha, exp_sub, le_div_iff₀ (zero_lt_iff.2 exp_ne_zero), mul_comm]
lemma mul_eq_iff {a b : x.K} {m n : ℤ} (ha : Valued.v a = exp m) :
    Valued.v (a * b) = exp n ↔ Valued.v b = exp (n - m) := by
  rw [map_mul, ha, exp_sub, eq_div_iff exp_ne_zero, mul_comm]
lemma add_le_iff {a h : x.K} {m : ℤᵐ⁰} (hh : Valued.v h ≤ m) : Valued.v (a + h) ≤ m ↔ Valued.v a ≤ m :=
  ⟨fun e => by simpa using Valuation.map_sub_le _ e hh, fun e => Valuation.map_add_le _ e hh⟩
lemma add_eq_iff {a h : x.K} {m : ℤᵐ⁰} (hh : Valued.v h < m) : Valued.v (a + h) = m ↔ Valued.v a = m :=
  ⟨fun e => by
    rw [← add_sub_cancel_right a h, Valuation.map_sub_eq_of_lt_left _ (e ▸ hh), e],
    fun e => by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ hh), e]⟩
def ind (m : ℤ) (y : x.K) : ℂ := if Valued.v y ≤ exp m then 1 else 0
def IsSchwartzBruhatOfLevel (m : ℤ) (f : x.K → ℂ) : Prop :=
  (∀ y h, Valued.v h ≤ exp (-m) → f (y + h) = f y) ∧ ∀ y, f y ≠ 0 → Valued.v y ≤ exp m
lemma IsSchwartzBruhatOfLevel.mono {m n f} (h : IsSchwartzBruhatOfLevel (x := x) m f) (l : m ≤ n) : IsSchwartzBruhatOfLevel n f :=
  ⟨fun y a ha => h.1 y a (ha.trans (exp_le_exp.2 (neg_le_neg l))), fun y hy => (h.2 y hy).trans (exp_le_exp.2 l)⟩
lemma hasLevel_indicator (m : ℤ) : IsSchwartzBruhatOfLevel (x := x) |m| (ind m) :=
  ⟨fun y h hh => by simp only [ind, add_le_iff (hh.trans (exp_le_exp.2 (neg_abs_le m)))],
    fun y hy => (by_contra fun e => hy (if_neg e) : Valued.v y ≤ exp m).trans (exp_le_exp.2 (le_abs_self m))⟩
lemma IsSchwartzBruhatOfLevel.scale {m f} (h : IsSchwartzBruhatOfLevel (x := x) m f) (a : x.Kˣ) : IsSchwartzBruhatOfLevel (m + |od a|) fun y : x.K => f (a * y) :=
  ⟨fun y b hb => by
    simp only [mul_add]
    exact h.1 _ _ (mul_le_exp (valued_eq_exp_neg_ord a).le hb (by have := neg_abs_le (od a); omega)),
  fun y hy => ((mul_le_iff (valued_eq_exp_neg_ord a)).1 (h.2 _ hy)).trans (exp_le_exp.2 (by have := le_abs_self (od a); omega))⟩
lemma IsSchwartzBruhatOfLevel.cont {m f} (h : IsSchwartzBruhatOfLevel (x := x) m f) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_)
  filter_upwards [((open_le x.v (-m)).preimage (continuous_sub_right y)).mem_nhds (x := y) (by simp)] with z hz
  rw [← add_sub_cancel y z, h.1 _ _ hz]
lemma cpt_le (x : Pt) (m : ℤ) : IsCompact {y : x.K | Valued.v y ≤ exp m} := by
  obtain ⟨a, ha⟩ := ex_val x m
  refine ((compact_O x.v).image (continuous_const_mul (a : x.K))).of_isClosed_subset (closed_le _ _) fun y hy =>
    ⟨(a : x.K)⁻¹ * y, ?_, by simp⟩
  exact mul_le_exp (m := -m) (k := 0) (by rw [map_inv₀, ha, exp_neg]) hy (by simp)
lemma continuous_additiveCharacter₂ (h : GoodPsi x ψ) : Continuous fun y => (ψ y : ℂ) := continuous_subtype_val.comp h.1
lemma psi_one (h : GoodPsi x ψ) {y : x.K} (hy : Valued.v y ≤ exp (nPsi x ψ)) : ψ y = 1 :=
  (trivial_on_ball_iff_le_conductor x h _).2 le_rfl y hy
lemma psi_ne (h : GoodPsi x ψ) : ∃ y : x.K, Valued.v y ≤ exp (nPsi x ψ + 1) ∧ (ψ y : ℂ) ≠ 1 := by
  by_contra! e
  have := (trivial_on_ball_iff_le_conductor x h _).1 fun y hy => Circle.ext (e y hy)
  omega
variable [dx.IsAddHaarMeasure]
lemma IsSchwartzBruhatOfLevel.int {m f} (h : IsSchwartzBruhatOfLevel (x := x) m f) : Integrable f dx :=
  h.cont.integrable_of_hasCompactSupport (.intro' (cpt_le x m) (closed_le _ _) fun y hy =>
    by_contra fun e => hy (h.2 y e))
lemma int_mul (a : x.Kˣ) (f : x.K → ℂ) : ∫ y, f (a * y) ∂dx = (x.q : ℂ) ^ od a * ∫ y, f y ∂dx := by
  rw [TA.integral_comp_mul_left_completion dx a.ne_zero, TA.norm_of_val _ (valued_eq_exp_neg_ord a), ← residueCard_cast_eq_qv]; simp
lemma int_tr {f : x.K → ℂ} {z : x.K} {c : ℂ} (h : ∀ y, f (y + z) = c * f y) (hc : c ≠ 1) : ∫ y, f y ∂dx = 0 := by
  have := integral_add_right_eq_self (μ := dx) f z
  simp only [h, integral_const_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left (sub_ne_zero.2 hc)
lemma integral_eq_zero_of_unit_eigen_ne_one {f : x.K → ℂ} {u : x.Kˣ} {c : ℂ} (hu : Valued.v (u : x.K) = 1) (h : ∀ y, f (u * y) = c * f y)
    (hc : c ≠ 1) : ∫ y, f y ∂dx = 0 := by
  have := int_mul (dx := dx) u f
  simp only [h, integral_const_mul, mem_localUnitGroup_iff_ord.1 (mem_localUnitGroup_iff_valued.2 hu), zpow_zero, one_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left (sub_ne_zero.2 hc)
lemma vol_pos : 0 < dx.real x.O :=
  ENNReal.toReal_pos ((open_le x.v 0).measure_ne_zero dx ⟨0, by simp⟩) (compact_O x.v).measure_lt_top.ne
lemma vol_ne : ((dx.real x.O : ℝ) : ℂ) ≠ 0 := by exact_mod_cast vol_pos.ne'
lemma int_ind' (m : ℤ) : ∫ y, ind m y ∂dx = (dx.real {y : x.K | Valued.v y ≤ exp m} : ℝ) := by
  have := integral_indicator_const (μ := dx) (1 : ℂ) (closed_le x.v (exp m)).measurableSet
  rw [Complex.real_smul, mul_one] at this
  rw [← this]; congr 1; funext y; simp [ind, Set.indicator_apply]
lemma int_ind (m : ℤ) : ∫ y, ind m y ∂dx = (x.q : ℂ) ^ m * (dx.real x.O : ℝ) := by
  obtain ⟨a, ha⟩ := ex_val x (-m)
  have := int_mul (dx := dx) a (ind 0)
  rw [int_ind', localOrd_eq_iff.2 ha] at this
  refine Eq.trans ?_ this
  simp only [ind, mul_le_iff ha]; simp
lemma int_ind_psi (h : GoodPsi x ψ) (m : ℤ) (y : x.K) : ∫ z, ind m z * ψ (z * y) ∂dx =
    (x.q : ℂ) ^ m * (dx.real x.O : ℝ) * ind (nPsi x ψ - m) y := by
  by_cases hy : Valued.v y ≤ exp (nPsi x ψ - m)
  · rw [ind, if_pos hy, mul_one, ← int_ind]
    congr 1; funext z; unfold ind; split_ifs with hz
    · rw [psi_one h (mul_le_exp hz hy (by omega))]; simp
    · simp
  · rw [ind, if_neg hy, mul_zero]
    obtain ⟨w, hw, h1⟩ := psi_ne h
    have y0 : y ≠ 0 := by rintro rfl; simp at hy
    rw [le_exp_iff y0] at hy
    have : Valued.v (w * y⁻¹) ≤ exp m := mul_le_exp (n := -log (Valued.v y)) hw
      (by rw [map_inv₀, exp_neg, exp_log ((Valuation.ne_zero_iff _).2 y0)]) (by omega)
    refine int_tr (z := w * y⁻¹) (fun z => ?_) h1
    simp only [ind, add_le_iff this, add_mul, inv_mul_cancel_right₀ y0, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
lemma integral_indicator_fourier_fubini (h : GoodPsi x ψ) {f : x.K → ℂ} (hf : Integrable f dx) (m : ℤ) (y₀ : x.K) :
    ∫ z, ind m z * ∫ y, f y * ψ (z * (y - y₀)) ∂dx ∂dx =
      (x.q : ℂ) ^ m * (dx.real x.O : ℝ) * ∫ y, f y * ind (nPsi x ψ - m) (y - y₀) ∂dx := by
  simp only [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap]
  · congr 1; funext y
    simp only [mul_right_comm _ (f y), integral_mul_const, int_ind_psi h]
  · exact ((hasLevel_indicator m).int.mul_prod hf).mul_bdd (c := 1) ((continuous_additiveCharacter₂ h).comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Circle.norm_coe _).le)
lemma IsSchwartzBruhatOfLevel.inv (h : GoodPsi x ψ) {m f} (hf : IsSchwartzBruhatOfLevel (x := x) m f) (H : ∀ z, ∫ y, f y * ψ (y * z) ∂dx = 0) (y₀) :
    f y₀ = 0 := by
  have := integral_indicator_fourier_fubini (dx := dx) h hf.int (nPsi x ψ + m) y₀
  have e : ∀ z, ∫ y, f y * ψ (z * (y - y₀)) ∂dx = 0 := fun z => by
    simp only [mul_comm z, sub_eq_add_neg, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul, ← mul_assoc,
      integral_mul_const, H, zero_mul]
  have e2 : ∀ y, f y * ind (nPsi x ψ - (nPsi x ψ + m)) (y - y₀) = f y₀ * ind (-m) (y - y₀) := fun y => by
    rw [sub_add_cancel_left]; unfold ind; split_ifs with hy
    · rw [← hf.1 y₀ _ hy, add_sub_cancel]
    · simp
  simp only [e, e2, mul_zero, integral_zero, integral_const_mul, integral_sub_right_eq_self (ind (-m)),
    int_ind] at this
  simpa [zpow_ne_zero _ (q_ne x), vol_pos.ne'] using this
end H
end IdelicClassFields
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace IdelicClassFields
namespace H
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K} {χ : x.Kˣ →* ℂˣ}
def cz (χ : x.Kˣ →* ℂˣ) (y : x.K) : ℂ := if h : y = 0 then 0 else ((χ (Units.mk0 y h))⁻¹ : ℂˣ)
lemma invCharExtendZero_coe_unit (a : x.Kˣ) : cz χ a = (χ a : ℂ)⁻¹ := by simp [cz]
lemma invCharExtendZero_unit_mul (a : x.Kˣ) (y : x.K) : cz χ (a * y) = (χ a : ℂ)⁻¹ * cz χ y := by
  by_cases h : y = 0
  · simp [h, cz]
  · lift y to x.Kˣ using Ne.isUnit h
    rw [← Units.val_mul, invCharExtendZero_coe_unit, invCharExtendZero_coe_unit, map_mul, Units.val_mul, mul_inv]
def Tr (χ : x.Kˣ →* ℂˣ) (m : ℤ) : Prop :=
  ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → Valued.v ((u : x.K) - 1) ≤ exp (-m) → χ u = 1
lemma Tr.mono {m n} (h : Tr χ m) (l : m ≤ n) : Tr χ n := fun u a b => h u a (b.trans (exp_le_exp.2 (neg_le_neg l)))
lemma tr_zero : Tr χ 0 ↔ ∀ u ∈ LocalUnitGroup x.v, χ u = 1 :=
  ⟨fun h u hu => h u (mem_localUnitGroup_iff_valued.1 hu) (Valuation.map_sub_le _ (mem_localUnitGroup_iff_valued.1 hu).le (by simp)),
    fun h u hu _ => h u (mem_localUnitGroup_iff_valued.2 hu)⟩
lemma tr_cond (hχ : Continuous χ) : Tr χ (cond x χ) := by
  have h' : Continuous fun a => (χ a : ℂ) := Units.continuous_val.comp hχ
  obtain ⟨n, hn⟩ := exists_higherUnitGroup_subset ((h'.tendsto' 1 1 (by simp))
    (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine Nat.sInf_mem (s := {m : ℕ | Tr χ m}) ⟨n.natAbs, fun u a b => Units.ext (no_small fun k => ?_)⟩
  have := hn (pow_mem (show u ∈ HigherUnitGroup x.v n from ⟨a, b.trans (exp_le_exp.2 (by omega))⟩) k)
  simpa [dist_eq_norm] using this
lemma cond_le {m : ℕ} (h : Tr χ m) : cond x χ ≤ m := Nat.sInf_le h
lemma tr_iff (hχ : Continuous χ) {m : ℕ} : Tr χ m ↔ cond x χ ≤ m :=
  ⟨cond_le, fun h => (tr_cond hχ).mono (by exact_mod_cast h)⟩
lemma not_tr (h : cond x χ ≠ 0) : ¬ Tr χ (cond x χ - 1) := fun e => by
  have := cond_le (χ := χ) (m := cond x χ - 1) (e.mono (by omega)); omega
lemma cond_zero (hχ : Continuous χ) : cond x χ = 0 ↔ ∀ u ∈ LocalUnitGroup x.v, χ u = 1 := by
  rw [← tr_zero, ← Nat.le_zero, ← tr_iff hχ]; rfl
lemma cond_inv : cond x χ⁻¹ = cond x χ := by simp [WeilGroupLocal.cond]
lemma exp_lt {a : ℤᵐ⁰} {m n : ℤ} (h : a ≤ exp m) (l : m < n) : a < exp n := h.trans_lt (exp_lt_exp.2 l)
lemma ex_unit {z : x.K} (h : Valued.v z < 1) : ∃ u : x.Kˣ, (u : x.K) = 1 + z ∧ Valued.v (u : x.K) = 1 := by
  have : Valued.v (1 + z) = 1 := (add_eq_iff h).2 (map_one _)
  exact ⟨Units.mk0 (1 + z) fun e => by simp [e] at this, rfl, this⟩
lemma val_div {y h : x.K} {k m : ℤ} (hy : Valued.v y = exp k) (hh : Valued.v h ≤ exp m) :
    Valued.v (h / y) ≤ exp (m - k) := by
  rw [map_div₀, hy, exp_sub]; gcongr; exact zero_le
lemma ne_of_val {y : x.K} {k : ℤ} (hy : Valued.v y = exp k) : y ≠ 0 := by
  rintro rfl; exact exp_ne_zero (hy.symm.trans (map_zero _))
lemma invCharExtendZero_add_of_valuation_le {m k : ℤ} (H : Tr χ m) (m0 : 0 < m) {y h : x.K} (hy : Valued.v y = exp k)
    (hh : Valued.v h ≤ exp (k - m)) : cz χ (y + h) = cz χ y := by
  have h1 := val_div hy hh
  obtain ⟨u, e, hu⟩ := ex_unit (exp_lt h1 (n := 0) (by omega))
  have := invCharExtendZero_unit_mul (χ := χ) u y
  rw [H u hu (by simpa [e] using h1), e, add_mul, div_mul_cancel₀ _ (ne_of_val hy)] at this
  simpa using this
def sh (χ : x.Kˣ →* ℂˣ) (m : ℤ) (y : x.K) : ℂ := if Valued.v y = exp m then cz χ y else 0
lemma sh_add {m k : ℤ} (H : Tr χ m) (m0 : 0 < m) (y : x.K) {h : x.K} (hh : Valued.v h ≤ exp (k - m)) :
    sh χ k (y + h) = sh χ k y := by
  simp only [sh, add_eq_iff (exp_lt hh (show k - m < k by omega))]
  split_ifs with hy
  · exact invCharExtendZero_add_of_valuation_le H m0 hy hh
  · rfl
lemma sh_mul (a : x.Kˣ) (k : ℤ) (y : x.K) : sh χ k (a * y) = (χ a : ℂ)⁻¹ * sh χ (k + od a) y := by
  simp only [sh, mul_eq_iff (valued_eq_exp_neg_ord a), sub_neg_eq_add, invCharExtendZero_unit_mul]; split_ifs <;> simp
lemma hasLevel_shellFunction (hχ : Continuous χ) (k : ℤ) : IsSchwartzBruhatOfLevel (|k| + cond x χ + 1) (sh χ k) :=
  ⟨fun y h hh => sh_add ((tr_cond hχ).mono (n := cond x χ + 1) (by omega)) (by omega) y
      (hh.trans (exp_le_exp.2 (by have := neg_abs_le k; omega))),
    fun y hy => (by_contra fun e => hy (if_neg e) : Valued.v y = exp k).le.trans
      (exp_le_exp.2 (by have := le_abs_self k; omega))⟩
lemma tate_ram (h : cond x χ ≠ 0) : tate x χ ψ dx = ∫ y, sh χ (cond x χ + nPsi x ψ) y * ψ y ∂dx := by
  rw [tate, if_neg h, ← integral_indicator (isClosed_eq (cont_val x.v) continuous_const).measurableSet]
  congr 1; funext y
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, sh, cz]
  split_ifs <;> simp
lemma ord_uniformizer_eq_one₂ (x : Pt) : od (Classical.epsilon fun π : x.Kˣ => x.Unif π) = 1 := localOrd_eq_iff.2
  (Classical.epsilon_spec (p := fun π : x.Kˣ => x.Unif π) ((ex_pi x.v).imp fun _ h => localOrd_eq_iff.1 h))
lemma unr_eq (h : ∀ u ∈ LocalUnitGroup x.v, χ u = 1) {π : x.Kˣ} (hπ : od π = 1) (a : x.Kˣ) : χ a = χ π ^ od a := by
  have := h _ (split hπ a)
  rwa [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at this
lemma tate_unr (hχ : Continuous χ) (h : cond x χ = 0) {γ : x.Kˣ} (hγ : od γ = nPsi x ψ) :
    tate x χ ψ dx = χ γ * (x.q : ℂ) ^ nPsi x ψ * (dx.real x.O : ℝ) := by
  rw [tate, if_pos h, unr_eq ((cond_zero hχ).1 h) (ord_uniformizer_eq_one₂ x) γ, hγ, mul_zpow, Units.val_zpow_eq_zpow_val]
variable [dx.IsAddHaarMeasure]
lemma shell_zero (g : GoodPsi x ψ) (hχ : Continuous χ) (h : cond x χ ≠ 0) {m : ℤ} (hm : m ≠ cond x χ + nPsi x ψ) :
    ∫ y, sh χ m y * ψ y ∂dx = 0 := by
  rcases hm.lt_or_gt with l | l
  · obtain ⟨u, h1, h2, h3⟩ := by simpa only [Tr, not_forall] using not_tr h
    refine integral_eq_zero_of_unit_eigen_ne_one h1 (c := (χ u : ℂ)⁻¹) (fun y => ?_) (by simpa using h3)
    rw [sh_mul, mem_localUnitGroup_iff_ord.1 (mem_localUnitGroup_iff_valued.2 h1), add_zero, mul_assoc]
    unfold sh; split_ifs with hy
    · rw [show u * y = y + (u - 1) * y by ring, AddChar.map_add_eq_mul,
        psi_one g (mul_le_exp h2 hy.le (by omega)), mul_one]
    · simp
  · obtain ⟨z, h1, h2⟩ := psi_ne g
    refine int_tr (z := z) (fun y => ?_) h2
    rw [sh_add (tr_cond hχ) (by omega) y (h1.trans (exp_le_exp.2 (by omega))), AddChar.map_add_eq_mul,
      Circle.coe_mul]; ring
def phi (χ : x.Kˣ →* ℂˣ) : x.K → ℂ := if cond x χ = 0 then ind 0 else sh χ 0
lemma hasLevel_localTestFunction (hχ : Continuous χ) : IsSchwartzBruhatOfLevel (cond x χ + 1) (phi χ) := by
  unfold phi; split_ifs
  · exact (hasLevel_indicator 0).mono (by simp only [abs_zero]; omega)
  · simpa using hasLevel_shellFunction hχ 0
lemma phi_one : phi χ 1 = 1 := by
  have := invCharExtendZero_coe_unit (χ := χ) 1
  unfold phi; split_ifs <;> simp_all [ind, sh]
lemma phi_hat (g : GoodPsi x ψ) (hχ : Continuous χ) {γ : x.Kˣ} (hγ : od γ = cond x χ + nPsi x ψ) (y : x.K) :
    ∫ z, phi χ z * ψ (z * y) ∂dx = (x.q : ℂ) ^ (-od γ) * (χ γ : ℂ)⁻¹ * tate x χ ψ dx * phi χ⁻¹ (γ * y) := by
  have q := q_ne x
  unfold phi
  rw [cond_inv]
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_add] at hγ
    rw [int_ind_psi g, tate_unr hχ h hγ, hγ]
    simp only [ind, mul_le_iff (valued_eq_exp_neg_ord γ), hγ, zpow_neg]
    simp; split_ifs
    · field_simp
    · rfl
  by_cases y0 : y = 0
  · obtain ⟨u, h1, h3⟩ := by simpa only [not_forall] using mt (cond_zero hχ).2 h
    have : sh χ⁻¹ 0 0 = 0 := by simp [sh]
    simp only [y0, mul_zero, this, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
    refine integral_eq_zero_of_unit_eigen_ne_one (mem_localUnitGroup_iff_valued.1 h1) (c := (χ u : ℂ)⁻¹) (fun y => ?_) (by simpa using h3)
    rw [sh_mul, mem_localUnitGroup_iff_ord.1 h1, add_zero]
  lift y to x.Kˣ using Ne.isUnit y0
  have e := int_mul (dx := dx) y fun z => sh χ (-od y) z * ψ z
  simp only [sh_mul, neg_add_cancel, mul_assoc, integral_const_mul] at e
  simp only [mul_comm (y : x.K)] at e
  rw [inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  rw [e, sh, ← Units.val_mul]
  split_ifs with k <;> rw [← neg_zero, ← localOrd_eq_iff, localOrd_mul] at k
  · rw [tate_ram h, ← hγ, show -od y = od γ by omega, show od y = -od γ by omega, invCharExtendZero_coe_unit]
    simp; field_simp
  · rw [shell_zero g hχ h (by omega)]; simp
end H
end IdelicClassFields
namespace IdelicClassFields
theorem tateNe : T.TateNe := fun x ψ dx χ g _ hχ h => by
  obtain ⟨γ, hγ⟩ := H.ex_val x (-(cond x χ + nPsi x ψ))
  have := (H.hasLevel_localTestFunction hχ).inv (dx := dx) g (fun z => by rw [H.phi_hat g hχ (localOrd_eq_iff.2 hγ), h]; simp) 1
  rw [H.phi_one] at this
  exact one_ne_zero this
end IdelicClassFields
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace IdelicClassFields
namespace H
lemma int_avg {G Q : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
    [μ.IsAddRightInvariant] [Fintype Q] (H : G → Prop) (Hs : ∀ a b, H a → H b → H (a - b)) (r : Q → G) {F η : G → ℂ}
    (hη : ∀ g, η g = if H g then 1 else 0) (iη : Integrable η μ) (h1 : ∀ g h, H h → F (g + h) = F g)
    (h2 : ∀ g, F g ≠ 0 → ∃ q, H (g - r q)) (h3 : ∀ q q', H (r q - r q') → q = q') :
    ∫ g, F g ∂μ = (∫ g, η g ∂μ) * ∑ q, F (r q) := by
  have : F = fun g => ∑ q, η (g - r q) * F (r q) := by
    funext g
    have e : ∀ q, H (g - r q) → F (r q) = F g := fun q hq => by rw [← h1 _ _ hq, add_sub_cancel]
    by_cases h : F g = 0
    · rw [h, Finset.sum_eq_zero fun q _ => ?_]
      rw [hη]; split_ifs with hq
      · rw [e q hq, h, mul_zero]
      · simp
    · obtain ⟨q, hq⟩ := h2 g h
      rw [Finset.sum_eq_single q (fun q' _ n => ?_) (by simp), hη, if_pos hq, one_mul, e q hq]
      rw [hη, if_neg fun hq' => n (h3 _ _ (by simpa using Hs _ _ hq hq')), zero_mul]
  conv_lhs => rw [this]
  rw [integral_finsetSum _ fun q _ => (iη.comp_sub_right _).mul_const _, Finset.mul_sum]
  simp only [integral_mul_const, integral_sub_right_eq_self η]
variable {k : Fld} [NumberField k]
def al (v : Pl k) : k →+* (ptV k v).K := algebraMap k (AdicCompletionAt v)
lemma valued_localEmbedding (v : Pl k) (a : k) : Valued.v (al v a) = v.valuation k a := val_alg v a
lemma valued_localEmbedding_integer_le_one (v : Pl k) (a : 𝓞 k) : Valued.v (al v a) ≤ 1 := (valued_localEmbedding v a).trans_le (v.valuation_le_one a)
lemma valued_localEmbedding_natCast_le_one (v : Pl k) (n : ℕ) : Valued.v (al v n) ≤ 1 := by simpa using valued_localEmbedding_integer_le_one v n
lemma int_of {q : k} (h : ∀ v, Valued.v (al v q) ≤ 1) : ∃ a : 𝓞 k, (a : k) = q :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one k q fun v => (valued_localEmbedding v q).symm.trans_le (h v)
lemma eventually_valued_localEmbedding_le_one (q : k) : ∀ᶠ v in cofinite, Valued.v (al v q) ≤ 1 := by
  by_cases h : q = 0
  · simp [h]
  · exact (val_one_ae h).mono fun v e => ((valued_localEmbedding v q).trans e).le
lemma al_ne (v : Pl k) {q : k} (h : q ≠ 0) : Valued.v (al v q) ≠ 0 := by simpa using h
lemma approx (z : ∀ v, (ptV k v).K) (hz : ∀ᶠ v in cofinite, Valued.v (z v) ≤ 1) {N : k} (hN : N ≠ 0) :
    ∃ q : k, ∀ v, Valued.v (z v - al v q) ≤ Valued.v (al v N) := by
  obtain ⟨q, -, h⟩ := TA.StrongApproximation₂.strong_approx (F := k) (fun v => (z v * al v N⁻¹ : (ptV k v).K))
    ((hz.and (eventually_valued_localEmbedding_le_one N⁻¹)).mono fun v h => (TA.mem_int_iff _).1 (show Valued.v (z v * al v N⁻¹) ≤ 1 by
      rw [map_mul]; exact mul_le_one' h.1 h.2)) ∅ one_pos
  refine ⟨N * q, fun v => ?_⟩
  have : Valued.v (z v * al v N⁻¹ - al v q) ≤ 1 := (TA.mem_int_iff _).2 (h v (by simp))
  rw [show z v - al v (N * q) = al v N * (z v * al v N⁻¹ - al v q) by
    rw [mul_sub, mul_left_comm, ← map_mul, mul_inv_cancel₀ hN, map_one, mul_one, map_mul], map_mul]
  exact mul_le_of_le_one_right' this
abbrev ps (v : Pl k) : AddChar (ptV k v).K Circle := psi (ptV k v)
lemma ps_int {v : Pl k} {y} (h : Valued.v y ≤ 1) : ps v y = 1 := (psi_std (ptV k v)).1 y h
lemma ps_ap {v : Pl k} {y : (ptV k v).K} {q : k} (h1 : Valued.v (y - al v q) ≤ 1)
    (h2 : ∀ w ≠ v, Valued.v (al w q) ≤ 1) : ps v y = eT q :=
  (psi_std (ptV k v)).eq (q := q) ⟨h1, fun w hw => (valued_localEmbedding w q).symm.trans_le (h2 w hw)⟩
lemma single_ae (v : Pl k) (y : (ptV k v).K) :
    ∀ᶠ w in cofinite, Valued.v (Pi.single (M := fun v => (ptV k v).K) v y w) ≤ 1 :=
  (eventually_cofinite_ne v).mono fun w hw => by rw [Pi.single_eq_of_ne hw]; simp
lemma eT_prod (T : Finset (Pl k)) : ∀ q : k, (∀ v ∉ T, Valued.v (al v q) ≤ 1) → eT q = ∏ v ∈ T, ps v (al v q) := by
  induction T using Finset.induction_on with
  | empty => intro q h; obtain ⟨a, rfl⟩ := int_of fun v => h v (by simp); simp [eT_int]
  | insert v T hv ih =>
    intro q h
    obtain ⟨r, hr⟩ := approx _ (single_ae v (al v q)) one_ne_zero
    simp only [map_one] at hr
    have h1 : Valued.v (al v q - al v r) ≤ 1 := by simpa using hr v
    have h2 : ∀ w ≠ v, Valued.v (al w r) ≤ 1 := fun w hw => by simpa [hw] using hr w
    rw [Finset.prod_insert hv, ps_ap h1 h2, ← add_sub_cancel r q, AddChar.map_add_eq_mul, ih (q - r) fun w hw => ?_]
    · congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [map_add (al w), AddChar.map_add_eq_mul, ps_int (h2 w (by rintro rfl; exact hv hw)), one_mul]
    · rw [map_sub]
      by_cases e : w = v
      · rwa [e]
      · exact Valuation.map_sub_le _ (h w (by simp [e, hw])) (h2 w e)
lemma dual_loc {y : k} (h : ∀ a : 𝓞 k, eT (a * y) = 1) (v : Pl k) {z} (hz : Valued.v z ≤ 1) :
    ps v (z * al v y) = 1 := by
  obtain ⟨⟨D, D0⟩, b, hb⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors (𝓞 k)) y
  have hD : ∀ w (t : (ptV k w).K), Valued.v t ≤ Valued.v (al w D) → Valued.v (t * al w y) ≤ 1 := fun w t ht => by
    have := valued_localEmbedding_integer_le_one w b
    rw [RingOfIntegers.coe_eq_algebraMap, hb, Algebra.smul_def, map_mul, map_mul] at this
    rw [map_mul]; exact (mul_le_mul_left ht _).trans this
  obtain ⟨q, hq⟩ := approx _ (single_ae v z) (N := D) (by simpa using nonZeroDivisors.ne_zero D0)
  have h1 : Valued.v (z - al v q) ≤ Valued.v (al v D) := by simpa using hq v
  have h2 : ∀ w ≠ v, Valued.v (al w q) ≤ Valued.v (al w D) := fun w hw => by simpa [hw] using hq w
  obtain ⟨a, rfl⟩ := int_of (q := q) fun w => by
    by_cases e : w = v
    · subst e; simpa using Valuation.map_sub_le _ hz (h1.trans (valued_localEmbedding_integer_le_one _ _))
    · exact (h2 w e).trans (valued_localEmbedding_integer_le_one _ _)
  rw [← h a]
  exact ps_ap (by rw [map_mul, ← sub_mul]; exact hD _ _ h1) fun w hw => by rw [map_mul]; exact hD _ _ (h2 w hw)
def lu (v : Pl k) : kˣ →* (ptV k v).Kˣ := Units.map (al v).toMonoidHom
lemma coe_localUnitEmbedding (v : Pl k) (u : kˣ) : (lu v u : (ptV k v).K) = al v u := rfl
lemma prod_formula (u : kˣ) (T : Finset (Pl k)) (h : ∀ v ∉ T, od (lu v u) = 0) :
    ∏ v ∈ T, ((ptV k v).q : ℝ) ^ od (lu v u) = |(Algebra.norm ℚ (u : k) : ℚ)| := by
  have := FinitePlace.prod_eq_inv_abs_norm u.ne_zero
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at this
  have e : ∀ v : Pl k, ‖FinitePlace.embedding v (u : k)‖ = (((ptV k v).q : ℝ) ^ od (lu v u))⁻¹ := fun v => by
    rw [← zpow_neg, residueCard_cast_eq_qv]; exact TA.norm_of_val _ (valued_eq_exp_neg_ord (lu v u))
  simp only [e] at this
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun n => hv (by simp [h v n]),
    Finset.prod_inv_distrib] at this
  exact inv_injective (by rw [this]; simp)
lemma exists_level (S : Finset (Pl k)) (m : Pl k → ℤ) : ∃ N : ℕ, 0 < N ∧ ∀ v ∈ S, Valued.v (al v N) ≤ exp (-m v) := by
  have h : ∀ v : Pl k, Valued.v (al v (Ideal.absNorm v.asIdeal ^ (m v).natAbs : ℕ)) ≤ exp (-m v) := fun v => by
    have : Valued.v (al v (Ideal.absNorm v.asIdeal : ℕ)) ≤ exp (-1) := by
      have := (v.valuation_lt_one_iff_mem (K := k) _).2 (Ideal.absNorm_mem v.asIdeal)
      rw [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, valued_localEmbedding]
      simpa using this
    rw [Nat.cast_pow, map_pow, map_pow]
    refine (pow_le_pow_left' this _).trans ?_
    rw [← WithZero.exp_nsmul, exp_le_exp]; simp [le_abs_self]
  refine ⟨∏ v ∈ S, Ideal.absNorm v.asIdeal ^ (m v).natAbs, Finset.prod_pos fun v _ => pow_pos
    (Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot)) _, fun v hv => ?_⟩
  rw [← Finset.mul_prod_erase _ _ hv, Nat.cast_mul, map_mul, map_mul]
  exact (mul_le_of_le_one_right' (valued_localEmbedding_natCast_le_one v _)).trans (h v)
end H
end IdelicClassFields
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace IdelicClassFields
namespace H
variable {k : Fld} [NumberField k]
abbrev LocalFunctionFamily (k : Fld) [NumberField k] : Type := ∀ v : Pl k, (ptV k v).K → ℂ
abbrev mu (v : Pl k) : Measure (ptV k v).K := sd (ptV k v) (ps v)
local instance instIsAddHaarMeasureLocal (v : Pl k) : (mu v).IsAddHaarMeasure := (psi'.sd _ _ (psi_good _)).1
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.IdelicClassFields.H.instIsAddHaarMeasureLocal
def AlmostEverywhereStandard (φ : LocalFunctionFamily k) : Prop := ∀ᶠ v in cofinite, φ v = ind 0
def LocalFunctionProduct (φ : LocalFunctionFamily k) (q : k) : ℂ := ∏' v, φ v (al v q)
def hat (φ : LocalFunctionFamily k) : LocalFunctionFamily k := fun v y => ∫ z, φ v z * ps v (z * y) ∂mu v
def vol (v : Pl k) : ℝ := (mu v).real (ptV k v).O
def Cst (k : Fld) [NumberField k] : ℝ := (√|(discr k : ℝ)| * ∏ᶠ v : Pl k, vol v)⁻¹
lemma ex_fin {p : Pl k → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ T : Finset (Pl k), ∀ v ∉ T, p v :=
  ⟨(eventually_cofinite.1 h).toFinset, fun v hv => by simpa using hv⟩
lemma vol_one {v : Pl k} (h : nPsi (ptV k v) (ps v) = 0) : vol v = 1 := by
  rw [vol, (psi'.sd _ _ (psi_good _)).2, h]; simp
lemma cst_pos : 0 < Cst k := inv_pos.2 (mul_pos (Real.sqrt_pos.2 (by simpa using discr_ne_zero k))
  (finprod_induction _ one_pos (fun _ _ => mul_pos) fun _ => vol_pos))
variable {φ : LocalFunctionFamily k}
lemma indicator_zero_eq_one_of_valued_le_one {x : Pt} {y : x.K} (h : Valued.v y ≤ 1) : ind 0 y = 1 := if_pos h
lemma localFunctionProduct_eq_finset_prod {q : k} {T : Finset (Pl k)} (h : ∀ v ∉ T, φ v = ind 0 ∧ Valued.v (al v q) ≤ 1) :
    LocalFunctionProduct φ q = ∏ v ∈ T, φ v (al v q) := tprod_eq_prod fun v hv => by rw [(h v hv).1, indicator_zero_eq_one_of_valued_le_one (h v hv).2]
lemma hasProd_localFunctionProduct (h : AlmostEverywhereStandard φ) (q : k) : HasProd (fun v => φ v (al v q)) (LocalFunctionProduct φ q) := by
  obtain ⟨T, hT⟩ := ex_fin (h.and (eventually_valued_localEmbedding_le_one q))
  exact (multipliable_of_ne_finset_one (s := T) fun v hv => by rw [(hT v hv).1, indicator_zero_eq_one_of_valued_le_one (hT v hv).2]).hasProd
lemma localFunctionProduct_eq_zero {q : k} (v : Pl k) (h : φ v (al v q) = 0) : LocalFunctionProduct φ q = 0 :=
  (hasProd_zero_of_exists_eq_zero ⟨v, h⟩).tprod_eq
lemma hat_ind {v} (h : φ v = ind 0) (h' : nPsi (ptV k v) (ps v) = 0) : hat φ v = ind 0 := by
  funext y
  rw [hat, h, int_ind_psi (psi_good _), h', ← vol, vol_one h']; simp
lemma AlmostEverywhereStandard.hat (h : AlmostEverywhereStandard φ) : AlmostEverywhereStandard (hat φ) := (h.and (psi'.ae k)).mono fun _ h => hat_ind h.1 h.2
def HasLevel₂ (N : ℕ) (φ : LocalFunctionFamily k) : Prop := ∀ v, (∀ y h, Valued.v h ≤ Valued.v (al v N) → φ v (y + h) = φ v y) ∧
  ∀ y, φ v y ≠ 0 → Valued.v (al v N * y) ≤ 1
lemma exists_hasLevel_of_almostEverywhereStandard (h : AlmostEverywhereStandard φ) (hl : ∀ v, ∃ m, IsSchwartzBruhatOfLevel m (φ v)) : ∃ N, 0 < N ∧ HasLevel₂ N φ := by
  obtain ⟨S, hS⟩ := ex_fin h
  choose m hm using hl
  obtain ⟨N, N0, hN⟩ := exists_level S m
  refine ⟨N, N0, fun v => ?_⟩
  obtain ⟨m, h1, h2⟩ : ∃ m, IsSchwartzBruhatOfLevel m (φ v) ∧ Valued.v (al v N) ≤ exp (-m) := by
    by_cases hv : v ∈ S
    · exact ⟨_, hm v, hN v hv⟩
    · exact ⟨0, by rw [hS v hv]; exact hasLevel_indicator 0, valued_localEmbedding_natCast_le_one v N⟩
  exact ⟨fun y a ha => h1.1 y a (ha.trans h2), fun y hy => mul_le_exp (k := 0) h2 (h1.2 y hy) (by simp)⟩
lemma HasLevel₂.lev {N : ℕ} (h : HasLevel₂ N φ) (N0 : 0 < N) : Lev N (LocalFunctionProduct φ) := by
  refine ⟨N0, fun q hq => int_of fun v => ?_, fun q a => ?_⟩
  · rw [map_mul]; exact (h v).2 _ fun e => hq (localFunctionProduct_eq_zero v e)
  · refine tprod_congr fun v => ?_
    rw [map_add, (h v).1]
    rw [map_mul, map_mul]; exact mul_le_of_le_one_right' (valued_localEmbedding_integer_le_one v a)
lemma HasLevel₂.ft {N : ℕ} (h : HasLevel₂ N φ) (N0 : 0 < N) (ha : AlmostEverywhereStandard φ) (hi : ∀ v, Integrable (φ v) (mu v)) (y : k) :
    FT N (LocalFunctionProduct φ) y = Cst k * LocalFunctionProduct (hat φ) y := by
  have hN : (N : k) ≠ 0 := by exact_mod_cast N0.ne'
  unfold FT
  split_ifs with A
  swap
  · obtain ⟨a, ha⟩ := not_forall.1 A
    obtain ⟨T, hT⟩ := ex_fin (eventually_valued_localEmbedding_le_one ((N : k) * (a : k) * y))
    rw [eT_prod T _ hT] at ha
    obtain ⟨v, -, hv⟩ := by simpa only [not_forall] using mt Finset.prod_eq_one ha
    refine (mul_eq_zero_of_right _ (localFunctionProduct_eq_zero v (int_tr (z := al v ((N : k) * (a : k))) (fun z => ?_)
      fun e => hv (Circle.ext e)))).symm
    rw [(h v).1, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul, ← map_mul]
    · ring
    · rw [map_mul, map_mul]; exact mul_le_of_le_one_right' (valued_localEmbedding_integer_le_one v a)
  obtain ⟨T, hT⟩ := ex_fin (((ha.and (psi'.ae k)).and (eventually_valued_localEmbedding_le_one y)).and (val_one_ae hN))
  simp only [← valued_localEmbedding] at hT
  have : Finite (𝓞 k ⧸ Ideal.span {(N : 𝓞 k) ^ 2}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [N0.ne'])
  have := Fintype.ofFinite (𝓞 k ⧸ Ideal.span {(N : 𝓞 k) ^ 2})
  let n := Units.mk0 _ hN
  have vn : ∀ v, Valued.v (al v N) = exp (-od (lu v n)) := fun v => valued_eq_exp_neg_ord (lu v n)
  have sf : ∀ v : T, SigmaFinite (mu v.1) := fun v => inferInstance
  have key := int_avg (μ := Measure.pi fun v : T => mu v.1)
    (fun g => ∀ v : T, Valued.v (g v) ≤ Valued.v (al v.1 N))
    (fun a b ha hb v => Valuation.map_sub_le _ (ha v) (hb v))
    (fun (x : 𝓞 k ⧸ Ideal.span {(N : 𝓞 k) ^ 2}) (v : T) => al v.1 (((Quotient.out x : 𝓞 k) : k) / N))
    (F := fun g => ∏ v : T, φ v (g v) * ps v.1 (g v * al v.1 y)) (η := fun g => ∏ v : T, ind (-od (lu v.1 n)) (g v))
    (fun g => by simp only [ind, vn, Finset.prod_boole]; simp)
    (Integrable.fintype_prod_dep fun v => (hasLevel_indicator _).int) (fun g t ht => Finset.prod_congr rfl fun v _ => ?_)
    (fun g hg => ?_) fun a b hab => ?_
  · rw [integral_fintype_prod_eq_prod fun (v : T) z => φ v z * ps v.1 (z * al v.1 y),
      integral_fintype_prod_eq_prod fun (v : T) => ind (-od (lu v.1 n))] at key
    rw [localFunctionProduct_eq_finset_prod (T := T) fun v hv => ⟨hat_ind (hT v hv).1.1.1 (hT v hv).1.1.2, (hT v hv).1.2⟩,
      ← Finset.prod_coe_sort, finsum_eq_sum_of_fintype]
    simp only [hat]
    rw [key, ← mul_assoc]
    congr 1
    · have e := prod_formula n T fun v hv => localOrd_eq_iff.2 (hT v hv).2
      have e2 : |(Algebra.norm ℚ (n : k) : ℚ)| = (N : ℚ) ^ Module.finrank ℚ k := by
        rw [show (n : k) = algebraMap ℚ k N by simp [n], Algebra.norm_algebraMap]; simp
      rw [e2] at e
      simp only [int_ind, Finset.prod_mul_distrib, zpow_neg, Finset.prod_inv_distrib]
      rw [Cst, finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun n =>
        hv (vol_one (hT v n).1.1.2), ← Finset.prod_coe_sort]
      rw [← Finset.prod_coe_sort] at e
      have e3 := congrArg (fun t : ℝ => (t : ℂ)) e
      have e4 : ∏ v : T, (vol v.1 : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => vol_ne
      push_cast at e3 ⊢
      rw [e3]; simp only [vol] at e4 ⊢; field_simp
    · refine Finset.sum_congr rfl fun x _ => ?_
      have i : ∀ v ∉ T, Valued.v (al v (((Quotient.out x : 𝓞 k) : k) / N)) ≤ 1 := fun v hv => by
        rw [map_div₀, map_div₀, (hT v hv).2, div_one]; exact valued_localEmbedding_integer_le_one _ _
      rw [localFunctionProduct_eq_finset_prod (T := T) fun v hv => ⟨(hT v hv).1.1.1, i v hv⟩, eT_prod T _ fun v hv => by
        rw [map_mul, map_mul]; exact mul_le_one' (i v hv) (hT v hv).1.2]
      simp only [Finset.prod_mul_distrib, ← map_mul]
      rw [Finset.prod_coe_sort T fun v => φ v (al v _), Finset.prod_coe_sort T fun v => (ps v (al v _) : ℂ)]
      congr 1; exact map_prod Circle.coeHom _ _
  · have := dual_loc (y := (N : k) * y) (fun a => by rw [mul_left_comm, ← mul_assoc]; exact A a) v.1
      (z := t v / al v.1 N) (by rw [map_div₀]; exact div_le_one_of_le₀ (ht v) zero_le)
    rw [map_mul (al v.1), ← mul_assoc, div_mul_cancel₀ _ (by simpa using hN)] at this
    rw [Pi.add_apply, (h v).1 _ _ (ht v), add_mul, AddChar.map_add_eq_mul, this, mul_one]
  · obtain ⟨q, hq⟩ := approx (fun v => if hv : v ∈ T then al v N * g ⟨v, hv⟩ else 0)
      (T.eventually_cofinite_notMem.mono fun v hv => by simp [hv]) (pow_ne_zero 2 hN)
    have sq : ∀ v, Valued.v (al v ((N : k) ^ 2)) ≤ 1 := fun v => Nat.cast_pow (α := k) N 2 ▸ valued_localEmbedding_natCast_le_one v (N ^ 2)
    obtain ⟨a, rfl⟩ := int_of (q := q) fun v => by
      have h1 := (hq v).trans (sq v)
      split_ifs at h1 with hv
      · simpa using Valuation.map_sub_le _ ((h v).2 _ (left_ne_zero_of_mul
          (Finset.prod_ne_zero_iff.1 hg ⟨v, hv⟩ (Finset.mem_univ _)))) h1
      · simpa using h1
    refine ⟨Ideal.Quotient.mk _ a, fun v => ?_⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out
      (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 k) ^ 2}) a)))
    have h1 := hq v
    rw [dif_pos v.2] at h1
    rw [Pi.sub_apply, eq_add_of_sub_eq hc.symm, ← mul_le_mul_iff_right₀ (zero_lt_iff.2 (al_ne v.1 hN)), ← map_mul,
      ← map_mul, ← map_mul, ← pow_two, mul_sub, ← map_mul, mul_div_cancel₀ _ hN]
    push_cast
    rw [map_add, add_comm, ← sub_sub]
    refine Valuation.map_sub_le _ h1 ?_
    rw [map_mul, map_mul]; exact mul_le_of_le_one_left' (valued_localEmbedding_integer_le_one _ _)
  · obtain ⟨c, hc⟩ := int_of (q := (((Quotient.out a : 𝓞 k) : k) / (N : k) - ((Quotient.out b : 𝓞 k) : k) / (N : k)) / (N : k)) fun v => by
      rw [map_div₀, map_div₀, map_sub]
      refine div_le_one_of_le₀ ?_ zero_le
      by_cases hv : v ∈ T
      · exact hab ⟨v, hv⟩
      · rw [← map_sub, ← sub_div, map_div₀, map_div₀, (hT v hv).2, div_one]
        simpa using valued_localEmbedding_integer_le_one v (Quotient.out a - Quotient.out b)
    rw [← Ideal.Quotient.mk_out a, ← Ideal.Quotient.mk_out b, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨c, RingOfIntegers.ext ?_⟩
    push_cast; simp only [← RingOfIntegers.coe_eq_algebraMap]; rw [hc]; field_simp
lemma fourier_localFunctionProduct (h : AlmostEverywhereStandard φ) (hl : ∀ v, ∃ m, IsSchwartzBruhatOfLevel m (φ v)) :
    ∃ N, Lev N (LocalFunctionProduct φ) ∧ FT N (LocalFunctionProduct φ) = fun y => Cst k * LocalFunctionProduct (hat φ) y := by
  obtain ⟨N, N0, hN⟩ := exists_hasLevel_of_almostEverywhereStandard h hl
  exact ⟨N, hN.lev N0, funext (hN.ft N0 h fun v => (hl v).choose_spec.int)⟩
end H
end IdelicClassFields
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace IdelicClassFields
namespace H
variable {k : Fld} [NumberField k] {ω : IdeleGroup₂ k →* ℂˣ}
def ec (v : Pl k) : IdeleGroup₂ k →* (ptV k v).Kˣ := evI v
lemma localComponent_principalIdele (v : Pl k) (u : kˣ) : ec v (principalIdele₃ k u) = lu v u := Units.ext rfl
lemma eventually_ord_localComponent_eq_zero (a : IdeleGroup₂ k) : ∀ᶠ v in cofinite, od (ec v a) = 0 :=
  (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2.mono fun _ h => localOrd_eq_iff.2 h
def dv (a : IdeleGroup₂ k) : Pl k →₀ ℤ := Finsupp.ofSupportFinite (fun v => od (ec v a)) (eventually_cofinite.1 (eventually_ord_localComponent_eq_zero a))
lemma ideleDivisor_apply (a : IdeleGroup₂ k) (v) : dv a v = od (ec v a) := rfl
lemma ideleDivisor_mul₂ (a b : IdeleGroup₂ k) : dv (a * b) = dv a + dv b := Finsupp.ext fun v => by
  simp only [ideleDivisor_apply, map_mul, localOrd_mul, Finsupp.add_apply]
lemma exists_ideleDivisor_eq (e : Pl k →₀ ℤ) : ∃ a, dv a = e := by
  choose b hb using fun v => ex_val (ptV k v) (-e v)
  obtain ⟨y, hy⟩ := exists_unit (E := k) (fun v => (b v : (ptV k v).K)) (fun v => (b v).ne_zero)
    (e.support.eventually_cofinite_notMem.mono fun v hv => (hb v).trans (by rw [Finsupp.notMem_support_iff.1 hv]; rfl))
  exact ⟨(1, y), Finsupp.ext fun v => localOrd_eq_iff.2 ((congrArg (fun t : (ptV k v).K => Valued.v t) (hy v)).trans (hb v))⟩
lemma mem_unitIdeles_iff_ord_eq_zero {a : IdeleGroup₂ k} : a ∈ UnitIdelesOutside ∅ ↔ ∀ v, od (ec v a) = 0 := by
  simp only [mem_unitIdelesOutside_iff, Set.mem_empty_iff_false, not_false_iff, forall_true_left]
  exact forall_congr' fun v => (localOrd_eq_iff (a := ec v a) (n := 0)).symm
lemma ideleDivisor_eq_iff_mem_unitIdeles {a b : IdeleGroup₂ k} : dv a = dv b ↔ a⁻¹ * b ∈ UnitIdelesOutside ∅ := by
  rw [mem_unitIdeles_iff_ord_eq_zero, Finsupp.ext_iff]
  refine forall_congr' fun v => ?_
  rw [map_mul, localOrd_mul, map_inv, ← zpow_neg_one, localOrd_zpow, ideleDivisor_apply, ideleDivisor_apply]; omega
lemma mem_globalUnitGroup_iff_principal_mem {u : kˣ} : u ∈ GlobalUnitGroup k ↔ principalIdele₃ k u ∈ UnitIdelesOutside ∅ := by
  rw [mem_unitIdeles_iff_ord_eq_zero]
  simp only [localComponent_principalIdele, localOrd_eq_iff, coe_localUnitEmbedding]
  refine ⟨fun ⟨e, he⟩ v => ?_, fun h => ?_⟩
  · subst he
    have h1 := valued_localEmbedding_integer_le_one v e
    have h2 := valued_localEmbedding_integer_le_one v (e⁻¹ : (𝓞 k)ˣ)
    refine le_antisymm h1 (not_lt.1 fun l => ?_)
    have := mul_lt_one_of_lt_of_le l h2
    erw [← map_mul, ← map_mul, ← map_mul (algebraMap (𝓞 k) k)] at this
    simp at this
  · obtain ⟨a, ha⟩ := int_of fun v => (h v).le
    obtain ⟨b, hb⟩ := int_of (q := (u : k)⁻¹) fun v => by rw [map_inv₀, map_inv₀, h v]; simp
    have : a * b = 1 := RingOfIntegers.ext (by
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul]; simp only [← RingOfIntegers.coe_eq_algebraMap]; rw [ha, hb]; simp)
    exact ⟨Units.mkOfMulEqOne a b this, Units.ext ha⟩
def UnitPrincipalIdeles (k : Fld) [NumberField k] : Subgroup (IdeleGroup₂ k) := UnitIdelesOutside ∅ ⊔ (principalIdele₃ k).range
local instance instFiniteIndexUnitPrincipalIdeles : (UnitPrincipalIdeles k).FiniteIndex :=
  (openSub k (UnitPrincipalIdeles k) (Subgroup.isOpen_mono le_sup_left (isOpen_unitIdelesOutside _))).2.2.1 le_sup_right
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.IdelicClassFields.H.instFiniteIndexUnitPrincipalIdeles
lemma principalIdele_mem_unitPrincipalIdeles (u : kˣ) : principalIdele₃ k u ∈ UnitPrincipalIdeles k := Subgroup.mem_sup_right ⟨_, rfl⟩
lemma mem_unitPrincipalIdeles_of_mem_unitIdeles {a : IdeleGroup₂ k} (h : a ∈ UnitIdelesOutside ∅) : a ∈ UnitPrincipalIdeles k := Subgroup.mem_sup_left h
lemma cls_bij {I : Type} (a : I → IdeleGroup₂ k) (h : Function.Bijective fun i => (a i : IdeleGroup₂ k ⧸ UnitPrincipalIdeles k)) :
    Function.Bijective fun p : I × (kˣ ⧸ GlobalUnitGroup k) => dv (a p.1 * principalIdele₃ k p.2.out) := by
  refine ⟨fun ⟨i, q⟩ ⟨j, r⟩ e => ?_, fun e => ?_⟩
  · rw [ideleDivisor_eq_iff_mem_unitIdeles] at e
    obtain rfl : i = j := h.1 (by
      have := QuotientGroup.eq.2 (mem_unitPrincipalIdeles_of_mem_unitIdeles e)
      rwa [QuotientGroup.mk_mul_of_mem _ (principalIdele_mem_unitPrincipalIdeles _),
        QuotientGroup.mk_mul_of_mem _ (principalIdele_mem_unitPrincipalIdeles _)] at this)
    have : q = r := by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
      refine QuotientGroup.eq.2 (mem_globalUnitGroup_iff_principal_mem.2 ?_)
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul] at e
    rw [this]
  · obtain ⟨b, rfl⟩ := exists_ideleDivisor_eq e
    obtain ⟨i, hi⟩ := h.2 b
    obtain ⟨u, hu, _, ⟨x, rfl⟩, e⟩ := Subgroup.mem_sup.1 (QuotientGroup.eq.1 hi)
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (GlobalUnitGroup k) x
    refine ⟨(i, x), ideleDivisor_eq_iff_mem_unitIdeles.2 ?_⟩
    have := mul_mem hu (inv_mem (mem_globalUnitGroup_iff_principal_mem.1 t.2))
    convert this using 1
    rw [ht, mul_inv_rev, mul_assoc, ← e, map_mul, mul_inv_rev, mul_assoc, mul_comm u, inv_mul_cancel_left, mul_comm]
def lg (a : IdeleGroup₂ k) : ℝ := (dv a).sum fun v n => n * Real.log (ptV k v).q
def ab (a : IdeleGroup₂ k) (s : ℂ) : ℂ := Complex.exp (-lg a * s)
lemma ab_ne (a : IdeleGroup₂ k) (s) : ab a s ≠ 0 := Complex.exp_ne_zero _
lemma ideleLog_mul (a b : IdeleGroup₂ k) : lg (a * b) = lg a + lg b := by
  rw [lg, ideleDivisor_mul₂, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]; rfl
lemma ideleLog_div (a b : IdeleGroup₂ k) : lg (a / b) = lg a - lg b := by
  rw [eq_sub_iff_add_eq, ← ideleLog_mul, div_mul_cancel]
lemma ab_has (a : IdeleGroup₂ k) (s : ℂ) : HasProd (fun v => ((ptV k v).q : ℂ) ^ (-(od (ec v a) : ℂ) * s)) (ab a s) := by
  refine (?_ : _ = ab a s) ▸ hasProd_prod_of_ne_finset_one (s := (dv a).support) fun v hv => ?_
  · symm; rw [ab, lg, Finsupp.sum]; push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Complex.cpow_def_of_ne_zero (q_ne _), ideleDivisor_apply]; congr 1; ring
  · rw [← ideleDivisor_apply, Finsupp.notMem_support_iff.1 hv]; simp
lemma absPow_principalIdele_eq_abs_norm_cpow (u : kˣ) (s : ℂ) : ab (principalIdele₃ k u) s = ((|(Algebra.norm ℚ (u : k) : ℚ)| : ℝ) : ℂ) ^ (-s) := by
  have h := prod_formula u (dv (principalIdele₃ k u)).support fun v hv => Finsupp.notMem_support_iff.1 hv
  rw [Rat.cast_abs] at h
  have p : (0 : ℝ) < |((Algebra.norm ℚ (u : k) : ℚ) : ℝ)| := by
    rw [← h]; exact Finset.prod_pos fun v _ => zpow_pos (q_pos _) _
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'), ← Complex.ofReal_log p.le, ← h,
    Real.log_prod fun v _ => zpow_ne_zero _ (q_pos _).ne', ab, lg]
  simp only [Real.log_zpow, neg_mul, mul_neg]; rfl
def lc (ω : IdeleGroup₂ k →* ℂˣ) (v : Pl k) : (ptV k v).Kˣ →* ℂˣ := ω.comp (atI v)
lemma lc_inv (v : Pl k) : lc ω⁻¹ v = (lc ω v)⁻¹ := rfl
def wf (ω : IdeleGroup₂ k →* ℂˣ) (a : IdeleGroup₂ k) : ℂ := ω (1, a.2)
lemma wf_mul (a b : IdeleGroup₂ k) : wf ω (a * b) = wf ω a * wf ω b := by
  rw [wf, wf, wf, ← Units.val_mul, ← map_mul]; simp
lemma wf_ne (a : IdeleGroup₂ k) : wf ω a ≠ 0 := Units.ne_zero _
lemma wf_inv (a : IdeleGroup₂ k) : wf ω⁻¹ a = (wf ω a)⁻¹ := by simp [wf]
lemma isOpenKernelHeckeCharacter_inv (h : IsOpenKernelHeckeCharacter ω) : IsOpenKernelHeckeCharacter ω⁻¹ := ⟨by convert h.1 using 2; ext; simp, by simp [h.2]⟩
lemma odd_inv : odd ω⁻¹ = odd ω := by simp [odd]
variable (h : IsOpenKernelHeckeCharacter ω)
include h
lemma continuous_openKernelHeckeCharacter : Continuous ω := continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr (by
  filter_upwards [h.1.mem_nhds (one_mem _)] with a ha using ha.symm))
lemma lc_cont (v) : Continuous (lc ω v) := (continuous_openKernelHeckeCharacter h).comp (B.continuous_localIdele₃ v)
lemma wf_has (a : IdeleGroup₂ k) : HasProd (fun v => (lc ω v (ec v a) : ℂ)) (wf ω a) :=
  ((Units.continuous_val.comp (continuous_openKernelHeckeCharacter h)).tendsto _).comp (tends_prod a) |>.congr fun S => by
    simp only [Function.comp, map_prod, Units.coe_prod]; rfl
lemma unr_iff {v} : cond (ptV k v) (lc ω v) = 0 ↔ UnrAt ω v := cond_zero (lc_cont h v)
lemma unr_ae : ∀ᶠ v in cofinite, cond (ptV k v) (lc ω v) = 0 := by
  obtain ⟨S, hS⟩ := (openSub k _ h.1).2.1
  refine S.eventually_cofinite_notMem.mono fun v hv => (unr_iff h).2 fun u hu => hS _ (isLocalIdeleAt_localIdele v u).1 (fun w => ?_)
    fun w hw => (isLocalIdeleAt_localIdele v u).ne (by rintro rfl; exact hv hw)
  by_cases e : w = v
  · rwa [e, (isLocalIdeleAt_localIdele v u).self]
  · rw [(isLocalIdeleAt_localIdele v u).ne e]; exact one_mem _
lemma heckeCharacter_realPlace_eq_sign (w) (b : ℝˣ) : (ω (atR w b) : ℂ) = if w ∈ odd ω then (SignType.sign (b : ℝ) : ℂ) else 1 := by
  have pos : ∀ b : ℝˣ, 0 < (b : ℝ) → ω (atR w b) = 1 := fun b hb => (openSub k _ h.1).1 ⟨rfl, fun v => by
    change 0 < ((Pi.mulSingle (M := fun _ => ℝˣ) w b v : ℝˣ) : ℝ)
    by_cases e : v = w
    · simpa [e]
    · simp [e]⟩
  rcases b.ne_zero.lt_or_gt with l | l
  · have e : ω (atR w b) = ω (atR w (-1)) := by
      rw [show b = -1 * -b by simp, map_mul, map_mul, pos (-b) (by simpa), mul_one]
    have e2 : (ω (atR w (-1)) : ℂ) * ω (atR w (-1)) = 1 := by rw [← Units.val_mul, ← map_mul, ← map_mul]; simp
    rw [e, sign_neg l]
    simp only [odd, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with c
    · simpa using (mul_self_eq_one_iff.1 e2).resolve_left fun e => c (Units.ext e)
    · simpa using c
  · simp [pos b l, sign_pos l]
lemma heckeCharacter_eq_prod_sign_mul_finitePart (a : IdeleGroup₂ k) : (ω a : ℂ) = (∏ w ∈ odd ω, (SignType.sign (a.1.1 w : ℝ) : ℂ)) * wf ω a := by
  have : ω ((1, a.1.2), 1) = 1 := (openSub k _ h.1).1 ⟨rfl, fun v => by simp⟩
  conv_lhs => rw [idele_eq_real_mul_complex_mul_finite a, map_mul, map_mul, this, mul_one, map_prod, Units.val_mul, Units.coe_prod]
  simp only [heckeCharacter_realPlace_eq_sign h, Finset.prod_ite_mem, Finset.univ_inter]; rfl
lemma heckeFinitePart_principalIdele_eq_sign (u : kˣ) : wf ω (principalIdele₃ k u) = sgn (odd ω) (u : k) := by
  have e := heckeCharacter_eq_prod_sign_mul_finitePart h (principalIdele₃ k u)
  have e' := heckeCharacter_eq_prod_sign_mul_finitePart (isOpenKernelHeckeCharacter_inv h) (principalIdele₃ k u)
  rw [h.2] at e
  have s : (∏ w ∈ odd ω, (SignType.sign ((principalIdele₃ k u).1.1 w : ℝ) : ℂ)) = sgn (odd ω) (u : k) := rfl
  have s2 : sgn (odd ω) (u : k) * sgn (odd ω) (u : k) = 1 := by
    rw [← s, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ => ?_
    rcases ((principalIdele₃ k u).1.1 w).ne_zero.lt_or_gt with l | l
    · simp [sign_neg l]
    · simp [sign_pos l]
  rw [s, Units.val_one] at e
  linear_combination -(sgn (odd ω) (u : k)) * e - wf ω (principalIdele₃ k u) * s2
lemma hc_le (v) : ‖hc ω v‖ ≤ 1 := by
  unfold hc; split_ifs
  · have := (openSub k _ h.1).2.2.1 (by rintro _ ⟨u, rfl⟩; exact h.2 u)
    have e := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (ω.ker.pow_index_mem (atI v (ex_pi v).choose))
    simp only [map_pow, Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at e
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) this.index_ne_zero).1 e).le
  · simp
end H
end IdelicClassFields
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace IdelicClassFields
namespace H
section loc
variable {x : Pt} {χ : x.Kˣ →* ℂˣ}
lemma ind_mul (a : x.Kˣ) (m : ℤ) (y : x.K) : ind (x := x) m (a * y) = ind (m + od a) y := by
  simp only [ind, mul_le_iff (valued_eq_exp_neg_ord a), sub_neg_eq_add]
lemma phi_unit (hχ : Continuous χ) {u : x.Kˣ} (hu : od u = 0) (y : x.K) : phi χ (u * y) = (χ u : ℂ)⁻¹ * phi χ y := by
  unfold phi; split_ifs with h
  · rw [ind_mul, hu, (cond_zero hχ).1 h u hu]; simp
  · rw [sh_mul, hu, add_zero]
lemma phi_val (hχ : Continuous χ) {π : x.Kˣ} (hπ : od π = 1) (b : x.Kˣ) : phi χ b * χ b =
    if 0 ≤ od b then (if cond x χ = 0 then (χ π : ℂ) else 0) ^ (od b).toNat else 0 := by
  unfold phi
  by_cases h : cond x χ = 0
  · have e : Valued.v (b : x.K) ≤ exp 0 ↔ 0 ≤ od b := by rw [valued_eq_exp_neg_ord, exp_le_exp, neg_nonpos]
    simp only [if_pos h, ind, e]
    split_ifs with l
    · rw [unr_eq ((cond_zero hχ).1 h) hπ b, one_mul, Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg l]
    · simp
  · have e : Valued.v (b : x.K) = exp 0 ↔ od b = 0 := (localOrd_eq_iff (a := b) (n := 0)).symm
    simp only [if_neg h, sh, e, invCharExtendZero_coe_unit]
    by_cases l : od b = 0
    · simp [l]
    · simp only [if_neg l, zero_mul]; split_ifs
      · rw [zero_pow (by omega)]
      · rfl
lemma phi_zero : phi χ 0 = if cond x χ = 0 then 1 else 0 := by
  unfold phi; split_ifs <;> simp [ind, sh]
end loc
variable {k : Fld} [NumberField k] {ω : IdeleGroup₂ k →* ℂˣ}
def fm (ω : IdeleGroup₂ k →* ℂˣ) (a : IdeleGroup₂ k) : LocalFunctionFamily k := fun v y => phi (lc ω v) (ec v a * y)
def tl (ω : IdeleGroup₂ k →* ℂˣ) (v : Pl k) : ℂ := tate (ptV k v) (lc ω v) (ps v) (mu v)
def IsConductorDifferentIdele (ω : IdeleGroup₂ k →* ℂˣ) (γ : IdeleGroup₂ k) : Prop := ∀ v, od (ec v γ) = cond (ptV k v) (lc ω v) + nPsi (ptV k v) (ps v)
variable (h : IsOpenKernelHeckeCharacter ω)
include h
lemma almostEverywhereStandard_testFamily (a : IdeleGroup₂ k) : AlmostEverywhereStandard (fm ω a) := ((unr_ae h).and (eventually_ord_localComponent_eq_zero a)).mono fun v e => by
  funext y
  simp only [fm, phi, if_pos e.1, ind_mul, e.2, add_zero]
lemma exists_hasLevel_testFamily (a : IdeleGroup₂ k) (v) : ∃ m, IsSchwartzBruhatOfLevel m (fm ω a v) := ⟨_, (hasLevel_localTestFunction (lc_cont h v)).scale _⟩
lemma ex_G : ∃ γ, IsConductorDifferentIdele ω γ := by
  obtain ⟨γ, e⟩ := exists_ideleDivisor_eq (k := k) (Finsupp.ofSupportFinite
    (fun v => (cond (ptV k v) (lc ω v) + nPsi (ptV k v) (ps v) : ℤ))
    (eventually_cofinite.1 (((unr_ae h).and (psi'.ae k)).mono fun v e => by simp [e.1, e.2])))
  exact ⟨γ, fun v => DFunLike.congr_fun e v⟩
lemma eventually_localFactor_eq_one_and_cond_eq_zero : ∀ᶠ v in cofinite, tl ω v = 1 ∧ cond (ptV k v) (lc ω v) = 0 ∧ nPsi (ptV k v) (ps v) = 0 :=
  ((unr_ae h).and (psi'.ae k)).mono fun v e => ⟨by
    rw [tl, tate_unr (lc_cont h v) e.1 (γ := 1) (by rw [e.2]; simp [od]), e.2, ← vol, vol_one e.2]; simp, e⟩
lemma hasProd_localFactor_and_tprod_ne_zero : HasProd (tl ω) (∏' v, tl ω v) ∧ ∏' v, tl ω v ≠ 0 := by
  obtain ⟨T, hT⟩ := ex_fin (eventually_localFactor_eq_one_and_cond_eq_zero h)
  have := hasProd_prod_of_ne_finset_one (L := .unconditional _) fun v hv => (hT v hv).1
  rw [this.tprod_eq]
  exact ⟨this, Finset.prod_ne_zero_iff.2 fun v _ => tateNe _ _ _ _ (psi_good _) inferInstance (lc_cont h v)⟩
lemma eps_ev {γ} (hγ : IsConductorDifferentIdele ω γ) : ∀ᶠ S : Finset (Pl k) in atTop, ∀ s,
    ∏ v ∈ S, heckeLocalEpsilonFactor k ω s v = (∏' v, tl ω v) * ab γ s := by
  obtain ⟨T, hT⟩ := ex_fin (eventually_localFactor_eq_one_and_cond_eq_zero h)
  have e : ∀ s v, heckeLocalEpsilonFactor k ω s v = tl ω v * ((ptV k v).q : ℂ) ^ (-(od (ec v γ) : ℂ) * s) := fun s v => by
    rw [heckeLocalEpsilonFactor, E.tate_mul_unramifiedQuasiCharacter, hγ, ← Real.rpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
      ← Complex.ofReal_neg, Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), Int.cast_neg]; rfl
  filter_upwards [eventually_ge_atTop T] with S hS s
  refine (hasProd_prod_of_ne_finset_one (L := .unconditional _) fun v hv => ?_).unique
    (((hasProd_localFactor_and_tprod_ne_zero h).1.mul (ab_has γ s)).congr_fun (e s))
  have := hT v fun e => hv (hS e)
  rw [e, hγ, this.1, this.2.1, this.2.2]; simp
lemma localFunctionProduct_fourier_testFamily {γ} (hγ : IsConductorDifferentIdele ω γ) (a : IdeleGroup₂ k) (y : k) : LocalFunctionProduct (hat (fm ω a)) y =
    ab a (-1) * (ab γ 1 * wf ω⁻¹ γ * (∏' v, tl ω v) * LocalFunctionProduct (fm ω⁻¹ (γ / a)) y) := by
  refine (hasProd_localFunctionProduct (almostEverywhereStandard_testFamily h a).hat y).unique (((ab_has a (-1)).mul ((((ab_has γ 1).mul
    (wf_has (isOpenKernelHeckeCharacter_inv h) γ)).mul (hasProd_localFactor_and_tprod_ne_zero h).1).mul (hasProd_localFunctionProduct (almostEverywhereStandard_testFamily (isOpenKernelHeckeCharacter_inv h) _) y))).congr_fun fun v => ?_)
  have e := int_mul (dx := mu v) (ec v a) fun z => phi (lc ω v) z * ps v (z * ((ec v a : (ptV k v).K)⁻¹ * al v y))
  simp only [mul_assoc, mul_left_comm (ec v a : (ptV k v).K), inv_mul_cancel_left₀ (ec v a).ne_zero] at e
  simp only [hat, fm]
  rw [e, phi_hat (psi_good _) (lc_cont h v) (hγ v), lc_inv, map_div, ← Complex.cpow_intCast, ← Complex.cpow_intCast]
  simp [tl, div_eq_mul_inv, mul_assoc]
lemma finiteFourier_localFunctionProduct_testFamily {γ} (hγ : IsConductorDifferentIdele ω γ) (a : IdeleGroup₂ k) : ∃ N, Lev N (LocalFunctionProduct (fm ω a)) ∧ FT N (LocalFunctionProduct (fm ω a)) = fun y =>
    (Cst k * ab a (-1) * (ab γ 1 * wf ω⁻¹ γ * ∏' v, tl ω v)) * LocalFunctionProduct (fm ω⁻¹ (γ / a)) y := by
  obtain ⟨N, h1, h2⟩ := fourier_localFunctionProduct (almostEverywhereStandard_testFamily h a) (exists_hasLevel_testFamily h a)
  exact ⟨N, h1, h2.trans (funext fun y => by rw [localFunctionProduct_fourier_testFamily h hγ]; ring)⟩
lemma localFunctionProduct_testFamily_unit_invariant (a : IdeleGroup₂ k) : ∀ e ∈ GlobalUnitGroup k, ∀ y, LocalFunctionProduct (fm ω a) (e * y) * sgn (odd ω) (e : k) = LocalFunctionProduct (fm ω a) y := by
  intro e he y
  rw [← heckeFinitePart_principalIdele_eq_sign h]
  refine ((hasProd_localFunctionProduct (almostEverywhereStandard_testFamily h a) _).mul (wf_has h _)).unique ((hasProd_localFunctionProduct (almostEverywhereStandard_testFamily h a) _).congr_fun fun v => ?_)
  simp only [fm]
  rw [map_mul, ← coe_localUnitEmbedding, mul_left_comm, ← localComponent_principalIdele, phi_unit (lc_cont h v) (mem_unitIdeles_iff_ord_eq_zero.1 (mem_globalUnitGroup_iff_principal_mem.1 he) v)]
  field_simp
lemma testFamily_term_eq_intExponentMonomial (a : IdeleGroup₂ k) (s : ℂ) (q : kˣ ⧸ GlobalUnitGroup k) : wf ω a * ab a s * UnitCosetDirichletTerm (GlobalUnitGroup k) (odd ω) (LocalFunctionProduct (fm ω a)) s q =
    intExponentMonomial (eulerTerm₂ (hc ω) s) (dv (a * principalIdele₃ k q.out)) := by
  have e : wf ω a * ab a s * UnitCosetDirichletTerm (GlobalUnitGroup k) (odd ω) (LocalFunctionProduct (fm ω a)) s q =
      LocalFunctionProduct (fm ω a) (q.out : kˣ) * wf ω (a * principalIdele₃ k q.out) * ab (a * principalIdele₃ k q.out) s := by
    rw [UnitCosetDirichletTerm, ← heckeFinitePart_principalIdele_eq_sign h, ← absPow_principalIdele_eq_abs_norm_cpow, wf_mul]
    simp only [ab, ideleLog_mul]; push_cast
    rw [neg_add, add_mul, Complex.exp_add]; ring
  rw [e]
  refine (((hasProd_localFunctionProduct (almostEverywhereStandard_testFamily h a) _).mul (wf_has h _)).mul (ab_has _ s)).unique
    ((hasProd_prod_of_ne_finset_one (f := fun v => if 0 ≤ dv (a * principalIdele₃ k q.out) v then
      eulerTerm₂ (hc ω) s v ^ (dv (a * principalIdele₃ k q.out) v).toNat else 0) fun v hv => by
        simp [Finsupp.notMem_support_iff.1 hv]).congr_fun fun v => ?_)
  simp only [fm]
  rw [← coe_localUnitEmbedding, ← localComponent_principalIdele, ← Units.val_mul, ← map_mul, phi_val (lc_cont h v) (ex_pi v).choose_spec, ideleDivisor_apply]
  simp only [unr_iff h]
  split_ifs with l c
  · rw [eulerTerm₂, hc, if_pos c, mul_pow, ← Complex.cpow_nat_mul, q_eq]
    congr 2
    rw [← Int.cast_natCast, Int.toNat_of_nonneg l]; ring
  · rw [eulerTerm₂, hc, if_neg c, zero_mul]
    by_cases z : od (ec v (a * principalIdele₃ k q.out)) = 0
    · rw [z]; simp
    · rw [zero_pow (by omega), zero_mul]
  · simp
lemma L_sum {I : Type} [Fintype I] (a : I → IdeleGroup₂ k) (ha : Function.Bijective fun i => (a i : IdeleGroup₂ k ⧸ UnitPrincipalIdeles k))
    {s : ℂ} (hs : 1 < s.re) :
    LFunctionOfCoefficients (hc ω) s = ∑ i, wf ω (a i) * ab (a i) s * ∑' q, UnitCosetDirichletTerm (GlobalUnitGroup k) (odd ω) (LocalFunctionProduct (fm ω (a i))) s q := by
  have H := (Equiv.ofBijective _ (cls_bij a ha)).hasSum_iff.2 (hasSum_intExponentMonomial_LFunction (hc_le h) hs)
  rw [← H.tsum_eq, H.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun q => (testFamily_term_eq_intExponentMonomial h _ s q).symm
lemma localFunctionProduct_testFamily_zero (a : IdeleGroup₂ k) : LocalFunctionProduct (fm ω a) 0 = if ∀ v, UnrAt ω v then 1 else 0 := by
  split_ifs with c
  · simp [LocalFunctionProduct, fm, phi_zero, unr_iff h, c]
  · obtain ⟨v, hv⟩ := not_forall.1 c
    exact localFunctionProduct_eq_zero v (by simp [fm, phi_zero, unr_iff h, hv])
lemma wf_Z (c : ∀ v, UnrAt ω v) (p : odd ω = ∅) : (∀ a, wf ω a = ω a) ∧ UnitPrincipalIdeles k ≤ ω.ker := by
  have e : ∀ a, wf ω a = ω a := fun a => by rw [heckeCharacter_eq_prod_sign_mul_finitePart h, p]; simp
  refine ⟨e, sup_le (fun a ha => Units.ext ?_) (by rintro _ ⟨u, rfl⟩; exact h.2 u)⟩
  rw [← e]
  exact (wf_has h a).unique (hasProd_one.congr_fun fun v => congrArg Units.val (c v _ (mem_unitIdeles_iff_ord_eq_zero.1 ha v)))
end H
end IdelicClassFields
end
end
end ComplementsTheory
