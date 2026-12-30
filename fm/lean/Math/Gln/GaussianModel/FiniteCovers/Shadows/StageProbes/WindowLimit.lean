import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.DivisorParts
import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Limits

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Low
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {L L₁ : Lin} [World L] [Sheaves L] [Places L] [World L₁] {Z : Flow} (S : Stage L Z) {B : ℝ} {U U' : Set Z} {V V' : L.Div}

namespace Low

theorem ae_exists_prime (D : PrimeDivisors L Nat.Primes) : ∀ᵐ v, ∃ p, ∀ q ≠ p, D.ord q v = 0 := by
  have (p q) (n : q ≠ p) : ∀ᵐ v, D.ord p v ≠ 0 → D.ord q v = 0 := by
    filter_upwards [order_inf (D.div_nonneg q) (D.div_nonneg p), order_smul (D.div_nonneg p) le_rfl] with v
    rw [D.div_inf n, zero_smul]; simp only [PrimeDivisors.ord]; grind
  filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 fun q => ae_all_iff.2 (this p q)] with v h
  by_cases! e : ∃ p, D.ord p v ≠ 0
  exacts [e.imp fun p a q n => h p q n a, ⟨default, fun q _ => e q⟩]

def marked (ξ : ℝ) (U : Set Z) : Set (PrimePlace L) := (S.T.θ · * (Z.real ξ)⁻¹) ⁻¹' U

theorem measurableSet_marked (ξ) (m : MeasurableSet U) : MeasurableSet (marked S ξ U) := m.preimage (by fun_prop)

variable {S} in
theorem log_mem {ξ ω} (h : ω ∈ marked S ξ (U ∩ Z.pos ⁻¹' Ioo (-B) B)) : Real.log ω.1 - ξ ∈ Ioo (-B) B := by
  simpa only [mem_preimage, S.T.pos_θ_mul_inv, Z.pos_real] using h.2

instance {ξ} : IsFiniteMeasure ((weights S.Θ.primes).restrict (marked S ξ (U ∩ Z.pos ⁻¹' Ioo (-B) B))) :=
  isFiniteMeasure_restrict.2 (weights_ne_top fun _ h => sub_le_iff_le_add.1 (log_mem h).2.le)

theorem tendsto_log : Tendsto (fun p : Nat.Primes => Real.log p) cofinite atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite)

theorem exists_window (ξ B) (m : MeasurableSet U) : ∃ V, IsWindow S ξ (U ∩ Z.pos ⁻¹' Ioo (-B) B) V := by
  classical
  choose V n e using fun p => (S.T.isPart p (measurable_mul_const (Z.real ξ)⁻¹ (m.inter (measurableSet_region Z B)))).exists_div
  have f := eventually_cofinite.1 (tendsto_log.eventually_ge_atTop (B + ξ))
  have w (p : Nat.Primes) : 0 ≤ Real.log p / p := by positivity
  refine ⟨∑ p ∈ f.toFinset, (Real.log p / p) • V p, Finset.sum_nonneg fun p _ => smul_div_nonneg (w p) (n p), ?_⟩
  filter_upwards [GaussianFoundations.Probe.ae_order_sum f.toFinset fun p => smul_div_nonneg (w p) (n p), ae_all_iff.2 fun p => order_smul (n p) (w p),
    ae_all_iff.2 e] with v a b c
  rw [a, finsum_eq_sum_of_support_subset (s := f.toFinset)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [b, c, indicator_apply, mem_ofPred_eq, mem_preimage]; split_ifs <;> simp
  · intro p h
    simpa using sub_lt_iff_lt_add.1 (log_mem (S := S) (ξ := ξ) (ω := (p, v)) (mem_of_indicator_ne_zero (left_ne_zero_of_mul h) :)).2

end Low

namespace IsWindow
variable {S} {ξ : ℝ} (h : IsWindow S ξ U V)
include h

theorem ae_eq : ∀ᵐ v, ∀ p, (∀ q ≠ p, S.Θ.primes.ord q v = 0) →
    order V v = (marked S ξ U).indicator 1 (p, v) * (Real.log p / p * S.Θ.primes.ord p v) :=
  h.order_eq.mono fun _ e p k => e.trans (finsum_eq_single _ p fun q n => by simp [k q n])

theorem order_marked (m : MeasurableSet U) :
    ∀ᵐ ω ∂(weights S.Θ.primes).restrict (marked S ξ U), order V ω.2 = Real.log ω.1 / ω.1 * S.Θ.primes.ord ω.1 ω.2 := by
  refine (ae_restrict_iff' (measurableSet_marked S ξ m)).2 (ae_weights.2 fun p => ae_weight.2 ?_)
  filter_upwards [h.ae_eq, ae_exists_prime S.Θ.primes] with v e ⟨q, k⟩ o a
  obtain rfl : p = q := not_not.1 fun n => o.ne' (k p n)
  simp [e p k, a]

theorem preserving (m : MeasurableSet U) : MeasurePreserving Prod.snd ((weights S.Θ.primes).restrict (marked S ξ U)) (weight V) := by
  refine ⟨measurable_snd, Measure.ext fun A a => ?_⟩
  have s p : MeasurableSet {v | (p, v) ∈ Prod.snd ⁻¹' A ∩ marked S ξ U} :=
    measurable_prodMk_left ((measurable_snd a).inter (measurableSet_marked S ξ m))
  rw [Measure.map_apply measurable_snd a, Measure.restrict_apply (measurable_snd a), weights_apply, weight, withDensity_apply _ a, ← lintegral_indicator a]
  simp only [placesOver, withDensity_apply _ (s _), ← lintegral_indicator (s _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_tsum fun p => (((measurable_order _).ennreal_ofReal.indicator (s p)).const_mul _).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_eq, ae_exists_prime S.Θ.primes] with v e ⟨p, k⟩
  rw [tsum_eq_single p fun q n => by simp [show order (S.Θ.primes.div q) v = 0 from k q n]]
  by_cases x : v ∈ A <;> by_cases y : (p, v) ∈ marked S ξ U <;> simp [x, y, e p k, ENNReal.ofReal_mul (show 0 ≤ Real.log p / p by positivity)]

theorem degree_eq₂ (m : MeasurableSet U) : ddeg V = (weights S.Θ.primes).real (marked S ξ U) := by
  have := integral_indicator_order .univ V
  rw [← (h.preserving m).measureReal_preimage nullMeasurableSet_univ] at this
  simpa [integral_order h.nonneg] using this

protected theorem inf (k : IsWindow S ξ U' V') : IsWindow S ξ (U ∩ U') (V ⊓ V') := ⟨le_inf h.nonneg k.nonneg, by
  filter_upwards [h.ae_eq, k.ae_eq, ae_exists_prime S.Θ.primes, order_inf h.nonneg k.nonneg] with v a b ⟨p, c⟩ e
  rw [e, a p c, b p c, finsum_eq_single _ p fun q n => by simp [c q n]]
  have : 0 ≤ Real.log p / p * S.Θ.primes.ord p v := mul_nonneg (by positivity) (order_nonneg ..)
  change _ = (marked S ξ U ∩ marked S ξ U').indicator (1 : PrimePlace L → ℝ) (p, v) * _
  by_cases x : (p, v) ∈ marked S ξ U <;> by_cases y : (p, v) ∈ marked S ξ U' <;> simp [x, y, this]⟩

end IsWindow

namespace Low
variable {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) {ξ : ℕ → ℝ}

structure Follows (ξ : ℕ → ℝ) (Q : Parts L₁ Z B) : Prop where
  far : Tendsto ξ 𝒰 atTop
  window {U : Set Z} : MeasurableSet U → ∀ n, IsWindow S (ξ n) (U ∩ Z.pos ⁻¹' Ioo (-B) B) (Λ.term n (Q.part U))

theorem tendsto_marked (m : MeasurableSet U) (n : area Z B (frontier U) = 0) :
    Tendsto (fun ξ => (weights S.Θ.primes).real (marked S ξ (U ∩ Z.pos ⁻¹' Ioo (-B) B))) atTop (𝓝 ((area Z B).real U)) := by
  have k := m.inter (measurableSet_region Z B)
  have z : volume (frontier (U ∩ Z.pos ⁻¹' Ioo (-B) B)) = 0 := by
    rw [Measure.restrict_apply' (measurableSet_region Z B)] at n
    refine measure_mono_null ((frontier_inter_subset ..).trans ?_) (measure_union_null n (null_frontier Z (convex_Ioo (-B) B)))
    rw [closure_eq_self_union_frontier]; grind
  convert (Averages.tendsto_total S.T (f := (U ∩ Z.pos ⁻¹' Ioo (-B) B).indicator 1)
    ⟨⟨measurable_one.indicator k, 1, fun _ => by simp only [indicator]; split_ifs <;> simp⟩, B, fun _ h => (abs_lt.2 (mem_of_indicator_ne_zero h).2).le⟩
    ((measure_eq_zero_iff_ae_notMem.1 z).mono fun _ => continuousOn_const.continuousAt_indicator)).comp
    ((tendsto_comap_iff (f := Z.real)).2 (by simpa [Function.comp_def] using! tendsto_id)) using 1
  · exact funext fun ξ => (integral_indicator_one (measurableSet_marked S ξ k)).symm
  · rw [integral_indicator_one k, measureReal_restrict_apply m]

omit [Sheaves L] [Places L] in
theorem tendsto_divisorDegree (V : L₁.Div) : Tendsto (fun n => ddeg (Λ.term n V)) 𝒰 (𝓝 (ddeg V)) := by simpa using Λ.tendsto_divisorDegree V

omit [Sheaves L] [Places L] in
theorem tendsto_gap (V V' : L₁.Div) : Tendsto (fun n => gap (Λ.term n V) (Λ.term n V')) 𝒰 (𝓝 (gap V V')) := by
  simpa only [gap, Λ.term_inf] using ((tendsto_divisorDegree Λ V).add (tendsto_divisorDegree Λ V')).sub ((tendsto_divisorDegree Λ (V ⊓ V')).const_mul 2)

theorem exists_follows (B : ℝ) (far : Tendsto ξ 𝒰 atTop) : ∃ Q : Parts L₁ Z B, Follows S Λ ξ Q := by
  have r := measurableSet_region Z B
  have bound {U V t} (m : MeasurableSet U) (h : IsWindow S t (U ∩ Z.pos ⁻¹' Ioo (-B) B) V) : ddeg |V| / 1 ≤ 8 * |B| + 4 := by
    rw [div_one, abs_of_nonneg h.nonneg, h.degree_eq₂ (m.inter r)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((weights_Icc_le (t - B) (t + B)).trans' (measure_mono fun ω k => ?_)).trans
      (ENNReal.ofReal_le_ofReal (by grind)))
    have := log_mem k; grind
  have (U : Set Z) : ∃ V, 0 ≤ V ∧ (MeasurableSet U → ∀ n, IsWindow S (ξ n) (U ∩ Z.pos ⁻¹' Ioo (-B) B) (Λ.term n V)) := by
    by_cases m : MeasurableSet U
    · choose V w using fun n => exists_window S (ξ n) B m
      obtain ⟨V', e⟩ := Λ.exists_div V (.of_forall fun n => bound m (w n))
      exact ⟨V', Λ.div_nonneg_iff.2 fun n => e n ▸ (w n).nonneg, fun _ n => e n ▸ w n⟩
    · exact ⟨0, le_rfl, fun h => (m h).elim⟩
  choose V p w using this
  have d {U} (m : MeasurableSet U) := (tendsto_divisorDegree Λ (V U)).congr fun n => (w U m n).degree_eq₂ (m.inter r)
  refine ⟨⟨V, p, fun m m' => tendsto_nhds_unique (tendsto_divisorDegree Λ _) ((d (m.inter m')).congr fun n => ?_),
    fun {U} m => tendsto_nhds_unique (((d m).add (d m.compl)).congr fun n => ?_) (d .univ),
    fun m n => tendsto_nhds_unique (d m) ((tendsto_marked S m n).comp far), fun {U} m => ?_⟩, far, w _⟩
  · rw [Λ.term_inf, ((w _ m n).inf (w _ m' n)).degree_eq₂ ((m.inter r).inter (m'.inter r)), ← inter_inter_distrib_right]
  · simpa [measureReal_restrict_apply' (measurableSet_marked S _ r)] using! measureReal_add_measureReal_compl
      (μ := (weights S.Θ.primes).restrict (marked S (ξ n) (univ ∩ Z.pos ⁻¹' Ioo (-B) B))) (measurableSet_marked S (ξ n) m)
  have : Unbounded (𝒰 : Filter ℕ) := ⟨⟨id, tendsto_id'.2 Λ.le_atTop⟩⟩
  obtain ⟨a, t, near⟩ := exists_slow (l := (𝒰 : Filter ℕ)) fun l : ℕ => (finite_Iic l).eventually_all.2 fun k _ =>
    (tendsto_gap Λ (V (U l)) (V (U k))).eventually_le_const (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := l)))
  obtain ⟨V', e⟩ := Λ.exists_div _ (.of_forall fun n => bound (m (a n)) (w _ (m (a n)) n))
  refine ⟨V', Λ.div_nonneg_iff.2 fun n => e n ▸ (w _ (m _) n).nonneg, fun k c h => (le_of_tendsto_of_tendsto (tendsto_gap Λ _ _)
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp t).const_add c) ?_).trans (add_zero c).le⟩
  filter_upwards [near, t.eventually_ge_atTop k] with n near l
  grw [e, near _ le_rfl k l, h _ l]; rfl

end Low
end FiniteCoverTheory.Shadows
