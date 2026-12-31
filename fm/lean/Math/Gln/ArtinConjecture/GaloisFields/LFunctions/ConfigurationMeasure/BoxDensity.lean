import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ConfigMeasureFubini
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem theta_pos (c : Consts) : 0 < c.ϑ := by
  unfold Consts.ϑ
  positivity

theorem H_one (ax : W.Ax c) (i : W.Fam) : 1 ≤ W.H c i :=
  Real.one_le_rpow (by have := ax.T1 i; linarith) (by have := ax.A1.2.1; linarith)

theorem pool_finite (ax : W.Ax c) (i : W.Fam) : {π | W.Pool c i π}.Finite := by
  obtain ⟨K, hK⟩ := ax.a4.count
  exact (hK (W.H c i) (H_one ax i)).1

theorem norm_integrand (s : ℂ) (t : ℝ) :
    ‖exp ((s - t * I) ^ 2)‖ = Real.exp (s.re ^ 2 - (s.im - t) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two]

theorem integrand_le (s : ℂ) (t : ℝ) (hs : |s.re| ≤ 1 / 2) :
    ‖exp ((s - t * I) ^ 2)‖ ≤ Real.exp (1 / 4) * Real.exp (-(s.im - t) ^ 2) := by
  rw [norm_integrand, ← Real.exp_add]
  apply Real.exp_le_exp.2
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  nlinarith

theorem exp_quarter : Real.exp (1 / 4) ≤ 2 := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
  linarith [show (1 : ℝ) / (1 - 1 / 4) ≤ 2 by norm_num]

theorem chi_diff (i : W.Fam) : Differentiable ℂ (W.χ c i) := by
  unfold TowerWithFamilies.χ
  refine Differentiable.const_mul ?_ _
  intro s₀
  set F' : ℂ → ℝ → ℂ := fun s t => exp ((s - t * I) ^ 2) * (2 * (s - t * I)) with hF'
  have hc : Continuous fun x : ℂ × ℝ => ‖F' x.1 x.2‖ := by fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_closedBall s₀ 1).prod
    (isCompact_uIcc (a := -2 * W.H c i) (b := 2 * W.H c i))).bddAbove_image hc.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := F') (bound := fun _ => M) (Metric.closedBall_mem_nhds s₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · exact Eventually.of_forall fun s => (by fun_prop : Continuous fun t : ℝ => exp ((s - t * I) ^ 2)).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun t : ℝ => exp ((s₀ - t * I) ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ => F' s₀ t).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht s hs => hM ⟨(s, t), ⟨hs, Set.uIoc_subset_uIcc ht⟩, rfl⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ s _ => ?_
    have h := ((((hasDerivAt_id s).sub_const ((t : ℂ) * I)).pow 2).cexp)
    simpa [hF'] using h

theorem chi_conj (i : W.Fam) (s : ℂ) : W.χ c i (conj s) = conj (W.χ c i s) := by
  unfold TowerWithFamilies.χ
  have hc : ∀ (f : ℝ → ℂ) (a b : ℝ), conj (∫ t in a..b, f t) = ∫ t in a..b, conj (f t) := fun f a b => by
    simp [intervalIntegral, integral_conj]
  rw [map_mul, map_inv₀, conj_ofReal, hc]
  congr 1
  have h := intervalIntegral.integral_comp_neg (a := -2 * W.H c i) (b := 2 * W.H c i)
    fun t : ℝ => exp ((conj s - t * I) ^ 2)
  rw [show -(2 * W.H c i) = -2 * W.H c i by ring, show -(-2 * W.H c i) = 2 * W.H c i by ring] at h
  rw [← h]
  congr 1
  funext t
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem chi_bound (ax : W.Ax c) (i : W.Fam) (s : ℂ) (hs : |s.re| ≤ 1 / 2) :
    ‖W.χ c i s‖ ≤ 2 ∧
      (5 / 2 * W.H c i ≤ |s.im| → ‖W.χ c i s‖ ≤ 8 * W.H c i * Real.exp (-(W.H c i) ^ 2 / 4)) := by
  have hH := H_one ax i
  have hle : -2 * W.H c i ≤ 2 * W.H c i := by linarith
  have hp : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hp1 : (Real.sqrt Real.pi)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three]))
  have e : ‖W.χ c i s‖ = (Real.sqrt Real.pi)⁻¹ *
      ‖∫ t in (-2 * W.H c i)..(2 * W.H c i), exp ((s - t * I) ^ 2)‖ := by
    simp [TowerWithFamilies.χ, abs_of_pos hp]
  have hg : Integrable fun t : ℝ => Real.exp (-(s.im - t) ^ 2) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).comp_sub_left s.im
  have hv : ∫ t : ℝ, Real.exp (-(s.im - t) ^ 2) = Real.sqrt Real.pi := by
    have := integral_sub_left_eq_self (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) volume s.im
    rw [integral_gaussian, div_one] at this
    simpa using this
  refine ⟨?_, fun him => ?_⟩
  · have h : ‖∫ t in (-2 * W.H c i)..(2 * W.H c i), exp ((s - t * I) ^ 2)‖ ≤
        Real.exp (1 / 4) * Real.sqrt Real.pi := by
      calc _ ≤ ∫ t in (-2 * W.H c i)..(2 * W.H c i), Real.exp (1 / 4) * Real.exp (-(s.im - t) ^ 2) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hle
              (Eventually.of_forall fun t _ => integrand_le s t hs) ?_
            exact (hg.const_mul _).intervalIntegrable
        _ ≤ ∫ t : ℝ, Real.exp (1 / 4) * Real.exp (-(s.im - t) ^ 2) := by
            rw [intervalIntegral.integral_of_le hle]
            exact setIntegral_le_integral (hg.const_mul _) (Eventually.of_forall fun t => by positivity)
        _ = _ := by rw [integral_const_mul, hv]
    rw [e]
    calc _ ≤ (Real.sqrt Real.pi)⁻¹ * (Real.exp (1 / 4) * Real.sqrt Real.pi) := by gcongr
      _ = Real.exp (1 / 4) := by field_simp
      _ ≤ 2 := exp_quarter
  · have h : ‖∫ t in (-2 * W.H c i)..(2 * W.H c i), exp ((s - t * I) ^ 2)‖ ≤
        2 * Real.exp (-(W.H c i) ^ 2 / 4) * |2 * W.H c i - (-2 * W.H c i)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le hle] at ht
      refine (integrand_le s t hs).trans ?_
      refine mul_le_mul exp_quarter (Real.exp_le_exp.2 ?_) (by positivity) (by norm_num)
      rcases le_abs.1 him with h | h <;> nlinarith [ht.1, ht.2]
    rw [e]
    calc _ ≤ 1 * (2 * Real.exp (-(W.H c i) ^ 2 / 4) * |2 * W.H c i - (-2 * W.H c i)|) := by gcongr
      _ = _ := by rw [abs_of_nonneg (by linarith)]; ring

theorem DD_ne_zero_of_re_eq_zero (ax : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) (z : ℂ)
    (hz : z.re = 0) : W.DD π π' z ≠ 0 := by
  obtain ⟨K, hK, hb⟩ := ax.a4.brumleyBound₂
  have hzt : z = (z.im : ℂ) * I := Complex.ext (by simp [hz]) (by simp)
  intro h0
  have h1 := hb π π' h h' z.im
  rw [← hzt, h0, norm_zero] at h1
  have := (ax.a4.rank π).2
  have := (ax.a4.rank π').2
  have : 0 < K * (B.cond π * B.cond π' * (1 + |z.im|)) ^ (-c.C) := by positivity
  linarith

theorem continuous_entirePairL_comp_box (ax : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {X : Type}
    [TopologicalSpace X] (z : X → ℂ) (hz : Continuous z) (hr : ∀ x, -c.ϑ ≤ (z x).re) :
    Continuous fun x => W.DD π π' (z x) :=
  (ax.a4.hol π π' h h').continuousOn.comp_continuous hz hr

theorem continuous_DL_comp (ax : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {X : Type}
    [TopologicalSpace X] (z : X → ℂ) (hz : Continuous z) (hr : ∀ x, -c.ϑ ≤ (z x).re) (h0 : ∀ x, (z x).re ≠ 0) :
    Continuous fun x => W.DL π π' (z x) := by
  unfold TowerWithFamilies.DL
  by_cases e : π = π'
  · simp only [if_pos e]
    exact ((continuous_entirePairL_comp_box ax h h' z hz hr).mul (hz.add continuous_const)).div₀ hz
      fun x hx => h0 x (by simp [hx])
  · simp only [if_neg e]
    exact continuous_entirePairL_comp_box ax h h' z hz hr

theorem continuous_DL_inv_comp (ax : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {X : Type}
    [TopologicalSpace X] (z : X → ℂ) (hz : Continuous z) (h0 : ∀ x, (z x).re = 0) :
    Continuous fun x => (W.DL π π' (z x))⁻¹ := by
  have hd := continuous_entirePairL_comp_box ax h h' z hz fun x => by linarith [h0 x, theta_pos c]
  have hn : ∀ x, W.DD π π' (z x) ≠ 0 := fun x => DD_ne_zero_of_re_eq_zero ax h h' _ (h0 x)
  unfold TowerWithFamilies.DL
  by_cases e : π = π'
  · simp only [if_pos e, inv_div]
    refine hz.div₀ (hd.mul (hz.add continuous_const)) fun x => mul_ne_zero (hn x) fun hx => ?_
    have := congrArg Complex.re hx
    simp [h0 x] at this
  · simp only [if_neg e]
    exact hd.inv₀ hn

theorem continuous_pairFactor_verticalLine (ax : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2 * c.y) {X : Type} [TopologicalSpace X]
    (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => W.pf 0 (π, σ + a x * I) (π', σ + b x * I) := by
  have hs : B.rank (B.star π) ≤ c.R := (ax.a4.star π).2.1.le.trans h
  have hs' : B.rank (B.star π') ≤ c.R := (ax.a4.star π').2.1.le.trans h'
  have hy : σ ≤ c.ϑ / 10 := by unfold Consts.y at hσ'; linarith
  have hθ := theta_pos c
  unfold TowerWithFamilies.pf
  refine (((continuous_DL_comp ax hs h' _ (by fun_prop) ?_ ?_).mul (continuous_DL_comp ax h hs' _ (by fun_prop) ?_ ?_)).mul
    (continuous_DL_inv_comp ax h h' _ (by fun_prop) ?_)).mul (continuous_DL_inv_comp ax h' h _ (by fun_prop) ?_)
  all_goals intro x; simp
  all_goals linarith

def dens (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (σ : ℝ) {k : ℕ} (π : Fin k → B.Form) (t : Fin k → ℝ) : ℂ :=
  (∏ a, ∏ b, if a < b then W.pf 0 (π a, σ + t a * I) (π b, σ + t b * I) else 1) *
    (∏ a, W.ω i (π a) (σ + t a * I) * W.χ c i (σ + t a * I))

theorem dens_cont (ax : W.Ax c) (i : W.Fam) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2 * c.y) {k : ℕ}
    (π : Fin k → B.Form) (h : ∀ a, W.Pool c i (π a)) : Continuous (dens W c i σ π) := by
  refine Continuous.mul (continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_)
    (continuous_finsetProd _ fun a _ => ?_)
  · by_cases e : a < b
    · simp only [if_pos e]
      exact continuous_pairFactor_verticalLine ax (h a).1 (h b).1 hσ hσ' _ _ (by fun_prop) (by fun_prop)
    · simp only [if_neg e]
      exact continuous_const
  · refine ((ax.a5.ωhol i (π a) (h a).1).continuousOn.comp_continuous (by fun_prop) fun t => ?_).mul
      ((chi_diff i).continuous.comp (by fun_prop))
    simp [hσ, hσ']

def box (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ : Fin k => Set.Icc (-3 * W.H c i) (3 * W.H c i)

def tup (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (k : ℕ) : Set (Fin k → B.Form) :=
  {π | (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R}

theorem finite_tup (ax : W.Ax c) (i : W.Fam) (k : ℕ) : (tup W c i k).Finite :=
  (Set.Finite.pi' fun _ : Fin k => pool_finite ax i).subset fun _ h => h.1

theorem nu_eq (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (Φ : List (Ptc B) → ℂ) :
    W.nu c i σ Φ = ∑ k ∈ Finset.range (c.R + 1), ((k.factorial : ℂ) * (2 * Real.pi) ^ k)⁻¹ *
      ∑ π ∈ (finite_tup ax i k).toFinset, ∫ t in box W c i k,
        dens W c i σ π t * Φ (List.ofFn fun a => (π a, σ + t a * I)) := by
  unfold TowerWithFamilies.nu
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact finsum_mem_eq_finite_toFinset_sum _ (finite_tup ax i k)

theorem box_compact (i : W.Fam) (k : ℕ) : IsCompact (box W c i k) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem nu_lin (ax : W.Ax c) (i : W.Fam) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2 * c.y)
    (Φ Ψ : List (Ptc B) → ℂ) (s : ℂ) (hΦ : ArtinGalois.MeanValueSeriesProperties.ContinuousOnLine W c i σ Φ) (hΨ : ArtinGalois.MeanValueSeriesProperties.ContinuousOnLine W c i σ Ψ) :
    W.nu c i σ (fun cf => s * Φ cf + Ψ cf) = s * W.nu c i σ Φ + W.nu c i σ Ψ := by
  simp only [nu_eq ax, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun π hπ => ?_
  rw [Set.Finite.mem_toFinset] at hπ
  have hd := dens_cont ax i hσ hσ' π hπ.1
  have iΦ := ((hd.mul (hΦ k π hπ.1)).continuousOn.integrableOn_compact (μ := volume) (box_compact (W := W) (c := c) i k))
  have iΨ := ((hd.mul (hΨ k π hπ.1)).continuousOn.integrableOn_compact (μ := volume) (box_compact (W := W) (c := c) i k))
  simp only [mul_add, ← mul_assoc, mul_comm _ s]
  simp only [mul_assoc]
  rw [integral_add, integral_const_mul]
  rotate_left
  · exact iΦ.const_mul s
  · exact iΨ
  ring

theorem nu_fubini (ax : W.Ax c) (i : W.Fam) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2 * c.y)
    {U : Type} [MeasurableSpace U] (m : Measure U) [SigmaFinite m] (Φ : U → List (Ptc B) → ℂ) (b : U → ℝ)
    (hb : Integrable b m)
    (h : ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) →
        Measurable (fun x : U × (Fin k → ℝ) => Φ x.1 (List.ofFn fun a => (π a, σ + x.2 a * I))) ∧
        ∀ u (t : Fin k → ℝ), k ≤ c.R → (∀ a, |t a| ≤ 3 * W.H c i) → ‖Φ u (List.ofFn fun a => (π a, σ + t a * I))‖ ≤ b u) :
    Integrable (fun u => W.nu c i σ (Φ u)) m ∧
      ∫ u, W.nu c i σ (Φ u) ∂m = W.nu c i σ fun cf => ∫ u, Φ u cf ∂m := by
  have key : ∀ k ∈ Finset.range (c.R + 1), ∀ π ∈ (finite_tup ax i k).toFinset,
      Integrable (fun x : U × (Fin k → ℝ) => dens W c i σ π x.2 * Φ x.1 (List.ofFn fun a => (π a, σ + x.2 a * I)))
        (m.prod (volume.restrict (box W c i k))) := by
    intro k hk π hπ
    rw [Set.Finite.mem_toFinset] at hπ
    have hd := dens_cont ax i hσ hσ' π hπ.1
    have hi := hd.norm.continuousOn.integrableOn_compact (μ := volume) (box_compact (W := W) (c := c) i k)
    refine Integrable.mono' (hb.mul_prod hi) ((hd.measurable.comp measurable_snd).mul (h k π hπ.1).1).aestronglyMeasurable ?_
    have hm : ∀ᵐ x : U × (Fin k → ℝ) ∂m.prod (volume.restrict (box W c i k)), x.2 ∈ box W c i k :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (box_compact (W := W) (c := c) i k).measurableSet)
    filter_upwards [hm] with x hx
    rw [norm_mul, mul_comm (b x.1)]
    refine mul_le_mul_of_nonneg_left ((h k π hπ.1).2 x.1 x.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) fun a => ?_)
      (norm_nonneg _)
    obtain ⟨h1, h2⟩ := hx a (Set.mem_univ a)
    exact abs_le.2 ⟨by linarith, h2⟩
  have int : ∀ k ∈ Finset.range (c.R + 1), Integrable (fun u => ((k.factorial : ℂ) * (2 * Real.pi) ^ k)⁻¹ *
      ∑ π ∈ (finite_tup ax i k).toFinset, ∫ t in box W c i k,
        dens W c i σ π t * Φ u (List.ofFn fun a => (π a, σ + t a * I))) m :=
    fun k hk => (integrable_finsetSum _ fun π hπ => (key k hk π hπ).integral_prod_left).const_mul _
  simp only [nu_eq ax]
  refine ⟨integrable_finsetSum _ int, ?_⟩
  rw [integral_finsetSum _ int]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, integral_finsetSum _ fun π hπ => (key k hk π hπ).integral_prod_left]
  congr 1
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [integral_integral_swap (key k hk π hπ)]
  simp only [integral_const_mul]

end ArtinGaloisProofs.ConfigMeasureFubini

theorem ArtinGalois.MeanValueTheory.nu_holds : ArtinGalois.MeanValueTheory.NuPropertiesClaim := by
  intro B c W ax i
  refine ⟨ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i, ArtinGaloisProofs.ConfigMeasureFubini.chi_diff i, fun s hs => ?_, fun σ hσ hσ' => ?_⟩
  · exact ⟨(ArtinGaloisProofs.ConfigMeasureFubini.chi_bound ax i s hs).1, ArtinGaloisProofs.ConfigMeasureFubini.chi_conj i s, (ArtinGaloisProofs.ConfigMeasureFubini.chi_bound ax i s hs).2⟩
  · exact ⟨ArtinGaloisProofs.ConfigMeasureFubini.nu_lin ax i hσ hσ', fun U _ m _ Φ b hb h => ArtinGaloisProofs.ConfigMeasureFubini.nu_fubini ax i hσ hσ' m Φ b hb h⟩
