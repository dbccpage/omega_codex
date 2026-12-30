import Mathlib

open Filter Topology Complex MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MajorArcGeometricSide

theorem zeta_le {s : ℝ} (hs : s ∈ Set.Ioc (1 : ℝ) 2) : ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 2 * (s - 1)⁻¹ := by
  have h0 : 0 < s - 1 := sub_pos.2 hs.1
  have h1 := ZetaAsymptotics.zeta_limit_aux1 hs.1
  have h2 : 0 ≤ s * ZetaAsymptotics.termTSum s := mul_nonneg (by linarith) (tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _)
  have h3 : 1 ≤ (s - 1)⁻¹ := (one_le_inv₀ h0).2 (by linarith [hs.2])
  have e : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s :=
    tsum_congr fun n => by rw [Real.rpow_neg (by positivity), one_div]; push_cast; rfl
  rw [(Real.summable_nat_rpow.2 (by linarith : -s < -1)).tsum_eq_zero_add, e, Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [one_div] at h1
  linarith

variable {P : Type}
theorem euler_le {Q : P → ℕ} (inj : Q.Injective) (pr : ∀ v, (Q v).Prime) {s : ℝ} (hs : s ∈ Set.Ioc (1 : ℝ) 2) (T : Finset P) :
    ∏ v ∈ T, (1 - (Q v : ℝ) ^ (-s))⁻¹ ≤ 2 * (s - 1)⁻¹ := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n : ℝ) ^ (-s), by simp⟩, fun a b => by
    simp only [Nat.cast_mul]; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have sm : Summable f := Real.summable_nat_rpow.2 (by linarith [hs.1] : -s < -1)
  have e := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers sm (T.image Q)
  rw [Finset.filter_true_of_mem (fun p hp => by obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hp; exact pr v),
    Finset.prod_image fun a _ b _ h => inj h] at e
  exact e.le.trans ((sm.tsum_subtype_le _ _ fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (zeta_le hs))

theorem local_le {x C : ℝ} {k : ℕ} (x0 : 0 ≤ x) (x1 : x < 1) (C0 : 0 ≤ C) (hk : C ≤ k) (t : Finset ℕ) :
    ∑ j ∈ t, (if j = 0 then 1 else C * x ^ j) ≤ (1 - x)⁻¹ ^ k := by
  have h : HasSum (fun j : ℕ => if j = 0 then 1 else C * x ^ j) (1 + C * ((1 - x)⁻¹ - 1)) := by
    have := ((hasSum_geometric_of_lt_one x0 x1).mul_left C).add (hasSum_ite_eq 0 (1 - C))
    convert this using 1
    · funext j; split_ifs with h <;> simp [h]
    · ring
  have y : 0 ≤ (1 - x)⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ (by linarith)).2 (by linarith))
  refine (sum_le_hasSum t (fun j _ => by split_ifs <;> positivity) h).trans ?_
  have := one_add_mul_le_pow (a := (1 - x)⁻¹ - 1) (by linarith) k
  rw [add_sub_cancel] at this
  nlinarith

theorem denoms {Q : P → ℕ} (inj : Q.Injective) (pr : ∀ v, (Q v).Prime) {s C : ℝ} (hs : s ∈ Set.Ioc (1 : ℝ) 2) {k : ℕ} (C0 : 0 ≤ C) (hk : C ≤ k)
    (u : Finset (P →₀ ℕ)) : ∑ n ∈ u, C ^ n.support.card * (n.prod fun v j => (Q v : ℝ) ^ j) ^ (-s) ≤ (2 * (s - 1)⁻¹) ^ k := by
  set w : P → ℕ → ℝ := fun v j => if j = 0 then 1 else C * ((Q v : ℝ) ^ (-s)) ^ j with hw
  have w0 v j : 0 ≤ w v j := by simp only [hw]; split_ifs <;> positivity
  have x1 v : (Q v : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (pr v).one_lt) (by linarith [hs.1])
  have e (n : P →₀ ℕ) : C ^ n.support.card * (n.prod fun v j => (Q v : ℝ) ^ j) ^ (-s) = n.prod w := by
    rw [Finsupp.prod, Finsupp.prod, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    simp only [hw, ite_eq_right (Finsupp.mem_support_iff.1 hv)]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (-s)]
  simp only [e]
  set T := u.biUnion Finsupp.support
  set t : P → Finset ℕ := fun v => u.image (· v)
  have hu : u ⊆ T.finsupp t := fun n hn => Finset.mem_finsupp_iff.2
    ⟨Finset.subset_biUnion_of_mem Finsupp.support hn, fun v _ => Finset.mem_image_of_mem _ hn⟩
  calc ∑ n ∈ u, n.prod w ≤ ∑ n ∈ T.finsupp t, n.prod w :=
        Finset.sum_le_sum_of_subset_of_nonneg hu fun n _ _ => Finset.prod_nonneg fun v _ => w0 _ _
    _ = ∏ v ∈ T, ∑ j ∈ t v, w v j := by
        rw [Finset.prod_sum, Finset.finsupp, Finset.sum_map]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Function.Embedding.coeFn_mk, Finsupp.prod_of_support_subset _ (Finsupp.support_indicator_subset _ _) w (fun _ _ => by simp [hw]),
          ← Finset.prod_attach]
        refine Finset.prod_congr rfl fun x _ => ?_
        simp [Finsupp.indicator_of_mem x.2]
    _ ≤ ∏ v ∈ T, (1 - (Q v : ℝ) ^ (-s))⁻¹ ^ k :=
        Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun j _ => w0 _ _) fun v _ => local_le (by positivity) (x1 v) C0 hk _
    _ ≤ _ := by
        rw [Finset.prod_pow]
        exact pow_le_pow_left₀ (Finset.prod_nonneg fun v _ => inv_nonneg.2 (sub_nonneg.2 (x1 v).le)) (euler_le inj pr hs T) k

theorem cover {X J : Type} [MeasurableSpace X] [Countable J] {μ : Measure X} {W : Set X} {g : X → ℝ} (hg : AEStronglyMeasurable g μ) (g0 : ∀ x, 0 ≤ g x)
    (B : J → Set X) (w b : J → ℝ) (h : ∀ x ∈ W, ∃ j, x ∈ B j ∧ g x ≤ w j) (hB : ∀ j, .ofReal (w j) * μ (B j) ≤ .ofReal (b j)) (b0 : ∀ j, 0 ≤ b j)
    {M : ℝ} (hM : ∀ u : Finset J, ∑ j ∈ u, b j ≤ M) : IntegrableOn g W μ ∧ ∫ x in W, g x ∂μ ≤ M := by
  have M0 : 0 ≤ M := by simpa using hM ∅
  have le : ∫⁻ x in W, .ofReal (g x) ∂μ ≤ .ofReal M :=
    calc _ ≤ ∫⁻ x in ⋃ j, B j ∩ {x | g x ≤ w j}, .ofReal (g x) ∂μ := lintegral_mono_set fun x hx => Set.mem_iUnion.2 (h x hx)
      _ ≤ ∑' j, ∫⁻ x in B j ∩ {x | g x ≤ w j}, .ofReal (g x) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' j, .ofReal (b j) := ENNReal.tsum_le_tsum fun j => by
          refine (setLIntegral_mono (g := fun _ => .ofReal (w j)) measurable_const fun x hx => ENNReal.ofReal_le_ofReal hx.2).trans ?_
          rw [setLIntegral_const]
          exact (mul_le_mul_right (measure_mono Set.inter_subset_left) _).trans (hB j)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg b0 (summable_of_sum_le b0 hM)]
          exact ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_le b0 hM)
  refine ⟨⟨hg.restrict, (hasFiniteIntegral_iff_ofReal (.of_forall g0)).2 (le.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall g0) hg.restrict]
  exact ENNReal.toReal_le_of_le_ofReal M0 le

theorem max_add {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] (a b : E) (h : ‖a - b‖ ≤ 1) : max 1 ‖a‖ = max 1 ‖b‖ := by
  have k (a b : E) (h : ‖a - b‖ ≤ 1) : max 1 ‖a‖ ≤ max 1 ‖b‖ := by
    have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this
    exact max_le (le_max_left _ _) (this.trans (max_le_max h le_rfl))
  exact le_antisymm (k a b h) (k b a (by rwa [norm_sub_rev]))

theorem trade {d u x : ℝ} {n A : ℕ} (d0 : 0 < d) (x0 : 0 ≤ x) (h : (n + 1) * Real.log d ≤ u) :
    d ^ ((n + 1) * A) ≤ Real.exp ((A + x) * u) * d ^ (-((n + 1) * x)) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos d0, Real.rpow_def_of_pos d0, ← Real.exp_add, Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ A + x)
  push_cast
  nlinarith

def ramp (x : ℝ) : ℝ := max 0 (min 1 x)
def tent (j : ℕ) (x : ℝ) : ℝ := ramp (x - j + 1) - ramp (x - (j + 1 : ℕ) + 1)
theorem continuous_ramp₂ : Continuous ramp := continuous_const.max (continuous_const.min continuous_id)
theorem ramp_nonneg_and_le_one (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem ramp_eq_zero_of_nonpos₂ {x : ℝ} (h : x ≤ 0) : ramp x = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem ramp_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by rw [ramp, min_eq_left h, max_eq_right zero_le_one]
theorem continuous_tent₂ (j : ℕ) : Continuous (tent j) := (continuous_ramp₂.comp (by fun_prop)).sub (continuous_ramp₂.comp (by fun_prop))
theorem norm_ramp_sub_le_one (x y : ℝ) : ‖((ramp x - ramp y : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ramp_nonneg_and_le_one x, ramp_nonneg_and_le_one y]
theorem norm_tent_le_one (j : ℕ) (x : ℝ) : ‖(tent j x : ℂ)‖ ≤ 1 := norm_ramp_sub_le_one _ _
theorem mem_Icc_of_tent_ne_zero {j : ℕ} {x : ℝ} (h : (tent j x : ℂ) ≠ 0) : j - 1 ≤ x ∧ x ≤ j + 1 := by
  refine ⟨not_lt.1 fun c => h ?_, not_lt.1 fun c => h ?_⟩
  · rw [tent, ramp_eq_zero_of_nonpos₂ (by linarith), ramp_eq_zero_of_nonpos₂ (by push_cast; linarith)]; simp
  · rw [tent, ramp_eq_one_of_one_le (by linarith), ramp_eq_one_of_one_le (by push_cast; linarith)]; simp

theorem tents {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} {l : X → ℝ} (hf : Integrable f μ) (hl : Measurable l) (h : ∀ x, f x ≠ 0 → 0 ≤ l x)
    (hs : Summable fun j => ∫ x, f x * tent j (l x) ∂μ) : ∑' j, ∫ x, f x * tent j (l x) ∂μ = ∫ x, f x ∂μ := by
  have i j : Integrable (fun x => f x * tent j (l x)) μ :=
    hf.mul_bdd (c := 1) (measurable_ofReal.comp ((continuous_tent₂ j).measurable.comp hl)).aestronglyMeasurable (.of_forall fun x => norm_tent_le_one _ _)
  have e N x : ∑ j ∈ Finset.range N, f x * tent j (l x) = f x * (ramp (l x - (0 : ℕ) + 1) - ramp (l x - N + 1) : ℝ) := by
    rw [← Finset.mul_sum, ← ofReal_sum, ← Finset.sum_range_sub' fun j : ℕ => ramp (l x - j + 1)]; rfl
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
  simp only [← integral_finsetSum _ fun j _ => i j]
  refine tendsto_integral_of_dominated_convergence _ (fun N => (integrable_finsetSum _ fun j _ => i j).1) hf.norm
    (fun N => .of_forall fun x => ?_) (.of_forall fun x => tendsto_const_nhds.congr' ?_)
  · rw [e, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_ramp_sub_le_one _ _)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (l x + 1)] with N hN
    rw [e]
    by_cases z : f x = 0
    · simp [z]
    · rw [ramp_eq_one_of_one_le (by push_cast; linarith [h x z]), ramp_eq_zero_of_nonpos₂ (by linarith)]; simp

theorem entire {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f l : X → ℂ} (hf : Continuous f) (cf : HasCompactSupport f) (hl : Continuous l) : Differentiable ℂ fun z => ∫ x, f x * cexp (z * l x) ∂μ := by
  intro s
  have he (z : ℂ) : Continuous fun x => cexp (z * l x) := (continuous_const.mul hl).cexp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun z x => f x * cexp (z * l x)) (F' := fun z x => f x * (cexp (z * l x) * l x))
    (bound := fun x => ‖f x‖ * (Real.exp ((‖s‖ + 1) * ‖l x‖) * ‖l x‖)) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun z => (hf.mul (he z)).aestronglyMeasurable) ((hf.mul (he s)).integrable_of_hasCompactSupport cf.mul_right)
    (hf.mul ((he s).mul hl)).aestronglyMeasurable (.of_forall fun x z hz => ?_) ?_ (.of_forall fun x z _ => ?_)).2.differentiableAt
  · have : ‖z‖ ≤ ‖s‖ + 1 := (norm_lt_of_mem_ball hz).le
    rw [norm_mul, norm_mul]
    gcongr
    refine (norm_exp_le_exp_norm _).trans ?_
    rw [norm_mul]
    gcongr
  · exact (hf.norm.mul ((Real.continuous_exp.comp (continuous_const.mul hl.norm)).mul hl.norm)).integrable_of_hasCompactSupport cf.norm.mul_right
  · exact ((hasDerivAt_mul_const (l x)).cexp).const_mul _

theorem geom {δ : ℝ} (h : 0 < δ) : HasSum (fun j : ℕ => Real.exp (-(δ * j))) (1 - Real.exp (-δ))⁻¹ := by
  convert hasSum_geometric_of_lt_one (Real.exp_pos (-δ)).le (Real.exp_lt_one_iff.2 (by linarith)) using 2
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem glue {J : ℕ → ℂ → ℂ} (hJ : ∀ j, Differentiable ℂ (J j)) {M : ℝ} (M0 : 0 ≤ M) {k : ℕ}
    (h : ∀ j, ∀ x ∈ Set.Ioc (1 : ℝ) 2, ∀ s : ℂ, x ≤ s.re → ‖J j s‖ ≤ M * Real.exp s.re * (x - 1)⁻¹ ^ k * Real.exp (-((s.re - x) * j))) :
    DifferentiableOn ℂ (fun s => ∑' j, J j s) {s | 1 < s.re} ∧ (∀ s : ℂ, 2 < s.re → Summable fun j => J j s) ∧
      ∀ s : ℂ, s.re ∈ Set.Ioc (1 : ℝ) 2 → ‖∑' j, J j s‖ ≤ M * (Real.exp 2 * 2 ^ k * 4) * (s.re - 1)⁻¹ ^ (k + 1) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have hs : 1 < s.re := hs
    obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 + 2 * δ < s.re :=
      ⟨min 1 ((s.re - 1) / 3), lt_min one_pos (by linarith), min_le_left _ _, by linarith [min_le_right 1 ((s.re - 1) / 3)]⟩
    have U : IsOpen {z : ℂ | 1 + 2 * δ < z.re ∧ z.re < s.re + 1} := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    refine ((differentiableOn_tsum_of_summable_norm ((geom d0).summable.mul_left (M * Real.exp (s.re + 1) * (1 + δ - 1)⁻¹ ^ k))
      (fun j => (hJ j).differentiableOn) U fun j z hz => ?_).differentiableAt (U.mem_nhds ⟨d2, by linarith⟩)).differentiableWithinAt
    refine (h j (1 + δ) ⟨by linarith, by linarith⟩ z (by linarith [hz.1])).trans ?_
    have : 0 < 1 + δ - 1 := by linarith
    gcongr
    exacts [hz.2.le, by linarith [hz.1]]
  · exact .of_norm_bounded ((geom (sub_pos.2 hs)).summable.mul_left _) fun j => h j 2 ⟨one_lt_two, le_rfl⟩ s hs.le
  · obtain ⟨δ, e⟩ : ∃ δ : ℝ, s.re = 1 + 2 * δ := ⟨(s.re - 1) / 2, by ring⟩
    have d0 : 0 < δ := by linarith [hs.1]
    have d1 : δ ≤ 1 := by linarith [hs.2]
    refine (tsum_of_norm_bounded ((geom d0).mul_left (M * Real.exp 2 * δ⁻¹ ^ k)) fun j => ?_).trans ?_
    · refine (h j (1 + δ) ⟨by linarith, by linarith⟩ s (by linarith)).trans ?_
      rw [add_sub_cancel_left, show s.re - (1 + δ) = δ by linarith]
      gcongr
      exact hs.2
    · have a : Real.exp (-δ) ≤ 1 - δ / 2 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        nlinarith [Real.add_one_le_exp δ, mul_nonneg d0.le (sub_nonneg.2 d1)]
      have b : (1 - Real.exp (-δ))⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
      rw [e, add_sub_cancel_left, mul_inv, mul_pow, pow_succ, pow_succ, inv_pow 2]
      field_simp
      ring

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MajorArcGeometricSide
