import Gln.GaussianModel.FiniteCovers.Companions.Boxes.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Heights

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Box Filter Topology MeasureTheory Set Real
open Integers (window placesOver PrimePlace primesIn)
open SlidingFunctions.Cells (Nearly onBand)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) {Y y : Z → L.SubspaceFlag}
  {m : Unit → Z → L.SubspaceFlag} {h c ε ξ P price price' t t' : ℝ}

theorem eventually_far (A : ℕ) : ∀ᶠ n : ℕ in atTop, log (n ^ A : ℕ) ^ 2 ≤ √n / 2 :=
  (tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_rpow_atTop 2 one_half_pos).const_mul_left (2 * A ^ 2 : ℝ)).eventuallyLE).mono fun n h => by
    rw [← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _), rpow_two] at h
    rw [Nat.cast_pow, log_pow]; linarith [le_of_abs_le h]

theorem eventually_pow {Q : ℕ → Prop} (h : ∀ᶠ j in atTop, Q j) (A : ℕ) (p : A ≠ 0 := by simp) : ∀ᶠ n in atTop, Q (n ^ A) := (tendsto_pow_atTop p).eventually h

theorem eventually_log {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ P : ℝ in atTop, ∀ p : Nat.Primes, P ≤ log p → Q p :=
  ((eventually_all_finite h).2 fun (p : Nat.Primes) _ => eventually_gt_atTop (log p)).mono fun _ k p l => by_contra fun n => (k p n).not_ge l

theorem defect_le (b : BddFlags Y) (p : 0 ≤ ε) (l : ∀ p : Nat.Primes, P ≤ log p →
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick h (Z.pos z) (p, v)) (Y z) (Y (z * T.θ (p, v))) ∂placesOver D p ≤ ε) : defect T Y h ξ P ≤ 4 * ε := by
  rw [defect, mean_swap (by fun_prop)]
  refine (window_le (a := ε) (by fun_prop) fun p m => ?_).trans (by grw [mass_le])
  rw [mean_swap (by fun_prop)]; exact l p (Integers.mem_primesIn.1 m).1

theorem price_d2_mixed_bound_norm_sq_sub (b : ∀ i, BddFlags (m i)) (l : t' ≤ t) (k : max 1 price * exp t ≤ max 1 price' * exp t') (z) :
    d2 (T.mixed (unitLoads Z price') m t' z) (T.mixed (unitLoads Z price) m t z) ^ 2 ≤
      ‖T.mixed (unitLoads Z price) m t z‖ ^ 2 - ‖T.mixed (unitLoads Z price') m t' z‖ ^ 2 := by
  refine le_trans (le_add_of_nonneg_right (mul_nonneg zero_le_two (sub_nonneg.2 ?_))) ((T.isAverage _ b t' z).le_rise (T.isAverage _ b t z))
  refine sub_le_sub (Finset.sum_le_sum fun i _ => T.respond_mono_unit ((unitLoads Z price).confined i) ((unitLoads Z price).nonneg i) (b i) _ _ l) ?_
  simp only [unitLoads_price, exp_sub, div_div_eq_mul_div, mul_right_comm _ _ (exp _)]
  gcongr ?_ * _ / _

theorem remoteBandCoherence_anti [Values T] {K} (b : ConstantMarks K m) : Antitone fun price => T.remoteBandCoherence (unitLoads Z price) m := fun _ _ l =>
  le_of_tendsto_of_tendsto' (Rigid.tendsto_remoteBandCoherence _ T b) (Rigid.tendsto_remoteBandCoherence _ T b) fun z =>
    sub_nonneg.1 ((sq_nonneg _).trans (price_d2_mixed_bound_norm_sq_sub T b.bddFlags le_rfl (by gcongr) z))

theorem price_mean_mixed_unitLoads_le_two_mul [Values T] [LieValues T] {Z' : Flow} [Linear Z'] (q : Onto Z Z') (p : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ {m : Unit → Z → L.SubspaceFlag} {price price'},
    (unitLoads Z price).Fine q j m → (unitLoads Z price').Fine q j m → T.remoteBandCoherence (unitLoads Z price) m - T.remoteBandCoherence (unitLoads Z price') m ≤ ε ^ 2 →
    ∀ t t', t' ≤ t → max 1 price * exp t ≤ max 1 price' * exp t' → ∀ ξ ≥ log j ^ 2,
      ∫ z in unitBand Z ξ, d2 (T.mixed (unitLoads Z price') m t' z) (T.mixed (unitLoads Z price) m t z) ≤ 2 * ε := by
  filter_upwards [T.mixed_norm q 1, (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (pow_pos p 2)] with j norm small m a a' f f' c t t' l k ξ far
  have b := f.bddFlags
  have := T.bddFlags_mixed (unitLoads Z a) b (measurable_const (a := t)) measurable_id'
  have := T.bddFlags_mixed (unitLoads Z a') b (measurable_const (a := t')) measurable_id'
  refine mean_le (fun z => ε + (|‖T.mixed (unitLoads Z a) m t z‖ ^ 2 - T.remoteBandCoherence (unitLoads Z a) m| +
    |‖T.mixed (unitLoads Z a') m t' z‖ ^ 2 - T.remoteBandCoherence (unitLoads Z a') m|) / (2 * ε)) (.of_forall fun z => ?_) ?_
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    refine le_trans ?_ (add_le_add (le_abs_self _) (neg_le_abs _))
    linarith [price_d2_mixed_bound_norm_sq_sub T b l k z, sq_nonneg (d2 (T.mixed (unitLoads Z a') m t' z) (T.mixed (unitLoads Z a) m t z) - ε)]
  · linear; grw [norm _ _ _ f t ξ far, norm _ _ _ f' t' ξ far, pow_one, small]; field_simp; norm_num

abbrev reply (Y y : Z → L.SubspaceFlag) (h : ℝ) (x : Z) (ω : PrimePlace L) : ℝ := response ω.2 (D.thick h (Z.pos x) ω) (y x⁻¹) (Y (x * T.θ ω))

def Knows (Y y : Z → L.SubspaceFlag) (h c ε P : ℝ) : Prop := ¬Nearly (onBand Z (-1)) c fun x => ¬Nearly (window D 1 P) ε (c ≤ reply T Y y h x ·)

theorem window_le_add (m : P ∈ Icc ξ (ξ + 1)) : window D 1 P ≤ window D 1 ξ + window D 1 (ξ + 1) := by
  simp only [window_eq_restrict]
  refine (Measure.restrict_union_le _ _).trans' (Measure.restrict_mono (fun ω => ?_) le_rfl)
  simp only [mem_union, mem_ofPred]; grind

theorem mean_respond_le (a : BddFlags Y) (b : BddFlags y) (p : 0 < h) (ξ) :
    letI seen (P) := ∫ x in unitBand Z (-1), ∫ ω, max (reply T Y y h x ω) 0 ∂window D 1 P
    ∫ z in unitBand Z ξ, T.respond ((unitBand Z 0).indicator fun _ => 1) y (-log h) z (Y z) ≤ seen ξ + seen (ξ + 1) := by
  let F (x : Z) (ω) := max (reply T Y y h x ω) 0
  let U := Z.pos ⁻¹' Icc (-1) 0
  have u : MeasurableSet U := Z.measurable_pos measurableSet_Icc
  let G (z : Z) (ω) := U.indicator (F · ω) (z * (T.θ ω)⁻¹)
  have g : BddReal fun x : Z × _ => G x.1 x.2 :=
    BddReal.indicator (U := (fun x : Z × _ => x.1 * (T.θ x.2)⁻¹) ⁻¹' U) (f := fun x => F (x.1 * (T.θ x.2)⁻¹) x.2) (by unfold F reply; fun_prop) (u.preimage (by fun_prop))
  have g' (z) : BddReal (G z) := g.comp measurable_prodMk_left
  have n (z ω) : 0 ≤ G z ω := indicator_nonneg (fun _ _ => le_max_right ..) _
  have each (P) : ∫ z in unitBand Z ξ, ∫ ω, G z ω ∂window D 1 P ≤ ∫ x in unitBand Z (-1), ∫ ω, F x ω ∂window D 1 P := by
    rw [mean_swap g, mean_swap (f := F) (by unfold F reply; fun_prop)]
    refine mean_mono (.of_forall fun ω => ?_) (.integral (g.comp measurable_swap)) (by unfold F reply; fun_prop)
    rw [mean_translate (U.indicator (F · ω)), setIntegral_indicator u]
    refine setIntegral_mono_set (BddReal.integrable (by unfold F reply; fun_prop)) (.of_forall fun _ => le_max_right ..) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (show volume (Z.pos ⁻¹' {0}) = 0 by simp [Z.volume_preimage_pos])] with x ne m
    exact ⟨m.2.1, (m.2.2.lt_of_ne ne).trans_le (by simp)⟩
  simp only [Frobenius.respond, integral_unitLoads]
  refine mean_le (fun z => ∫ ω, G z ω ∂window D 1 ξ + ∫ ω, G z ω ∂window D 1 (ξ + 1)) (ae_restrict_of_forall_mem (band_measurableSet ..) fun z m => ?_)
    ((mean_add (.integral g) (.integral g)).trans_le (add_le_add (each _) (each _))) (bddReal_window (by fun_prop) (by fun_prop)) (.add (.integral g) (.integral g))
  rw [← integral_add_measure (g' z).integrable (g' z).integrable]
  refine le_trans (mean_mono ((ae_window_mem_band T z).mono fun ω i => ?_) (by fun_prop) (g' z))
    (integral_mono_measure (window_le_add (Ico_subset_Icc_self m)) (.of_forall (n z)) (g' z).integrable)
  have e : Z.pos (z * (T.θ ω)⁻¹) = Z.pos z - log ω.1 := by simp [T.pos_θ, sub_eq_add_neg]
  rw [mem_band_iff_log_mem_Ico] at i
  refine le_trans ?_ (indicator_of_mem (s := U) ⟨by linarith [i.2], by linarith [i.1]⟩ _).ge
  refine le_max_of_le_left (le_of_eq ?_)
  rw [reply, e, inv_mul_cancel_right, mul_inv_rev, inv_inv]; congr 1
  simp only [PrimeDivisors.thick, exp_sub, exp_neg, exp_log p]; field_simp

theorem knows_of_mean (a : ∀ z, ‖Y z‖ ≤ 4) (b : ∀ ζ, ‖y ζ‖ ≤ 1) (p : 0 < ε) (l : ε ≤ c)
    (s : Nearly (onBand Z (-1)) ε fun x => ∃ r, Nearly (window D 1 P) ε (|reply T Y y h x · - r| ≤ ε))
    (big : 49 * c ≤ ∫ x in unitBand Z (-1), ∫ ω, max (reply T Y y h x ω) 0 ∂window D 1 P) : Knows T Y y h c ε P := fun k => by
  have pc := p.trans_le l
  have four (x ω) : max (reply T Y y h x ω) 0 ≤ 4 := 
    max_le ((le_of_abs_le (abs_rampPairing_le ..)).trans ((mul_le_of_le_one_left (Flag.norm_nonneg _) (b _)).trans (a _))) (by simp)
  have := Nearly.integral_le (f := fun x => ∫ ω, max (reply T Y y h x ω) 0 ∂window D 1 P) (c := 16 * c) (B := 16) ((s.and k).imp fun x ⟨⟨r, s⟩, k⟩ => by
    have : r ≤ c + ε := le_of_not_gt fun g => k (s.imp fun _ l => by linarith [(abs_le.1 l).1])
    grw [Nearly.integral_le (c := 3 * c) (s.imp fun _ k => max_le (by linarith [le_of_abs_le k]) (by positivity)) (by positivity) (by simp) (four x), mass_le]
    linarith) (by positivity) (by simp) fun x => by
      grw [(Nearly.of_forall (μ := window D 1 P) (four x) le_rfl).integral_le (by simp) (by simp) (four x), mass_le]; norm_num
  rw [probReal_univ] at this; linarith

theorem Knows.mono {ε' : ℝ} (k : Knows T Y y h c ε P) (l : ε ≤ ε') : Knows T Y y h c ε' P := fun n => k (n.imp fun _ a b => a (b.le l))

theorem nearly_between {Q : Z → Prop} (a : Nearly (onBand Z ξ) ε Q) (b : Nearly (onBand Z (ξ + 1)) ε Q) (m : P ∈ Icc ξ (ξ + 1)) :
    Nearly (onBand Z P) (ε + ε) Q := by
  have p := a.nonneg
  rw [Nearly.iff_le (by positivity)] at a b ⊢
  have : onBand Z P ≤ onBand Z ξ + onBand Z (ξ + 1) := by
    refine (Measure.restrict_union_le _ _).trans' (Measure.restrict_mono (fun ω => ?_) le_rfl)
    simp only [mem_union, unitBand, mem_preimage]; grind
  exact (this _).trans ((add_le_add a b).trans (ENNReal.ofReal_add p p).ge)

theorem nearly_translates {Q : Z → Prop} {η : ℝ} (k : ∀ x ∈ Icc (ξ + P) (ξ + P + 1), Nearly (onBand Z x) ε Q) (p : 0 < c) (l : 4 * ε ≤ c * η) :
    Nearly (onBand Z ξ) η fun z => Nearly (window D 1 P) c fun ω => Q (z * T.θ ω) :=
  have := (k (ξ + P) (by simp)).nonneg
  Nearly.translates (ε := ε) (fun p : Nat.Primes => log p) T.measurable_θ measurable_fst T.pos_θ
    ((ae_window D 1 P).mono fun _ m => k _ ⟨by linarith [m.1], by linarith [m.2]⟩) p (by grw [mass_le, l])

end FiniteCoverTheory.FrobeniusIntegralMatrices
