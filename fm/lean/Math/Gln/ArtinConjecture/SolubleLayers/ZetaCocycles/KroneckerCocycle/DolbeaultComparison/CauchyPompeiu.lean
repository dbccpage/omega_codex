import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.SectionGrowth

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open MeasureTheory Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem exists_intOp {K : Set (ℝ × ℝ)} (hK : IsCompact K) (k : ℝ × ℝ → ℂ) (φ : ℝ × ℝ → V) (hk : Continuous k) (hφ : Continuous φ) :
    ∃ E ∈ ops V, ∀ f z, E f z = ∫ t in K, k t * f (z + φ t) := by
  let F := fun (f : SmoothFunctionRing V) z => ∫ t in K, k t * f (z + φ t)
  have i : ∀ (f : SmoothFunctionRing V) z, IntegrableOn (fun t => k t * f (z + φ t)) K := fun f z => ContinuousOn.integrableOn_compact hK (by fun_prop)
  have key : ∀ f z, DifferentiableAt ℝ (F f) z ∧ ∀ v, fderiv ℝ (F f) z v = F (pd v f) z := fun f z => by
    have c := f.smooth.continuous_fderiv (by simp)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod hK).exists_bound_of_continuousOn
      (f := fun x => k x.2 • fderiv ℝ f (x.1 + φ x.2)) (by fun_prop)
    have i' : IntegrableOn (fun t => k t • fderiv ℝ f (z + φ t)) K := ContinuousOn.integrableOn_compact hK (by fun_prop)
    have : HasFDerivAt (F f) _ z := hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z t => k t • fderiv ℝ f (z + φ t))
      (bound := fun _ => C) (closedBall_mem_nhds z one_pos) (.of_forall fun z => (i f z).1) (i f z) i'.1
      (ae_restrict_of_forall_mem hK.measurableSet fun t ht y hy => hC (y, t) ⟨hy, ht⟩) (continuousOn_const.integrableOn_compact hK)
      (.of_forall fun t y _ => ((hasFDerivAt_comp_add_right _).2 (f.diff _).hasFDerivAt).const_mul (k t))
    exact ⟨this.differentiableAt, fun v => by rw [this.fderiv, ContinuousLinearMap.integral_apply i']; rfl⟩
  have s : ∀ (n : ℕ) f, ContDiff ℝ n (F f) := fun n => by
    induction n with
    | zero => exact fun f => contDiff_zero.2 (Differentiable.continuous fun z => (key f z).1)
    | succ n ih =>
      intro f
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      exact ⟨fun z => (key f z).1, by simp, fun v => by simpa only [(key f _).2] using ih (pd v f)⟩
  refine ⟨⟨⟨fun f => .mk (F f) (contDiff_infty.2 (s · f)), fun f g => SmoothFunctionRing.ext fun z => ?_⟩, fun c f => SmoothFunctionRing.ext fun z => ?_⟩,
    ⟨fun v f => SmoothFunctionRing.ext fun z => ((key f z).2 v).symm, fun a f => SmoothFunctionRing.ext fun z => ?_⟩, fun _ _ => rfl⟩
  · simpa [F, mul_add] using integral_add (i f z) (i g z)
  · simp [F, mul_left_comm _ c, integral_const_mul]
  · simp [F, add_sub_right_comm]

theorem dbar_smul_direction (c : ℂ) (v : V) (f z) : db (c • v) f z = star c * db v f z := by
  rw [← c.re_add_im]
  generalize c.re = a; generalize c.im = b
  simp [wd_apply, partialDeriv_apply₂, add_smul, mul_smul, smul_comm Complex.I (_ : ℝ), smul_smul Complex.I]
  linear_combination 2⁻¹ * b * fderiv ℝ f z (Complex.I • v) * Complex.I_sq

abbrev rect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-π) π

theorem pompeiu {χ χ' : ℝ → ℝ} (d : ∀ r, HasDerivAt χ (χ' r) r) (c' : Continuous χ') (a : V) : ∃ E ∈ ops V, ∀ f z,
    ((∀ w : ℂ, (f : SmoothFunctionRing V) (z + w • a) = 0) → E f z = 0) ∧ E (db a f) z + ∫ t in rect, χ' t.1 * f (z + t.1 • circleMap 0 1 t.2 • a) =
      ∫ θ in Icc (-π) π, χ 1 * f (z + circleMap 0 1 θ • a) - χ 0 * f z := by
  have c : Continuous χ := Differentiable.continuous fun r => (d r).differentiableAt
  have hK : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have i : ∀ {g : ℝ × ℝ → ℂ}, Continuous g → Integrable g (volume.restrict rect) := fun h => h.continuousOn.integrableOn_compact hK
  obtain ⟨E, o, hE⟩ := exists_intOp hK (fun t => 2 * χ t.1 * star (circleMap 0 1 t.2)) (fun t => t.1 • circleMap 0 1 t.2 • a)
    (by fun_prop) (by fun_prop)
  refine ⟨E, o, fun f z => ⟨fun h => by simp only [hE, ← smul_assoc, h, mul_zero, integral_zero], ?_⟩⟩
  have cf := f.smooth.continuous_fderiv (by simp)
  have ftc : ∀ {g g' : ℝ → ℂ} {a b}, a ≤ b → (∀ x, HasDerivAt g (g' x) x) → Continuous g' → ∫ x in Icc a b, g' x = g b - g a := fun l d c => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le l,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (c.intervalIntegrable _ _)]
  rw [hE, ← integral_add (i (by fun_prop)) (i (by fun_prop))]
  trans (∫ t in rect, χ' t.1 * f (z + t.1 • circleMap 0 1 t.2 • a) + χ t.1 * fderiv ℝ f (z + t.1 • circleMap 0 1 t.2 • a) (circleMap 0 1 t.2 • a)) +
    ∫ t in rect, Complex.I * χ t.1 * fderiv ℝ f (z + t.1 • circleMap 0 1 t.2 • a) (Complex.I • circleMap 0 1 t.2 • a)
  · rw [← integral_add (i (by fun_prop)) (i (by fun_prop))]
    congr 1; ext t
    rw [mul_assoc, ← dbar_smul_direction, wd_apply, partialDeriv_apply₂, partialDeriv_apply₂]; ring
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at i ⊢
  rw [integral_prod_symm _ (i (by fun_prop)), integral_prod _ (i (by fun_prop)), integral_Icc_eq_integral_Ioc (y := 1),
    setIntegral_eq_zero_of_forall_eq_zero (t := Ioc 0 1) fun r hr => ?_, add_zero]
  · congr 1; ext θ
    rw [ftc (g := fun r => χ r * f (z + r • circleMap 0 1 θ • a)) zero_le_one (fun r => ?_) (by fun_prop)]
    · simp
    · simpa using (d r).ofReal_comp.fun_mul ((f.diff _).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_id r).smul_const (circleMap 0 1 θ • a)).const_add z))
  · dsimp only
    rw [integral_const_mul, ftc (g := fun θ => r⁻¹ • f (z + r • circleMap 0 1 θ • a)) (by linarith [pi_pos]) (fun θ => ?_) (by fun_prop),
      ← periodic_circleMap 0 1 (-π), show -π + 2 * π = π by ring, sub_self, mul_zero]
    have := ((f.diff _).hasFDerivAt.comp_hasDerivAt θ ((((hasDerivAt_circleMap 0 1 θ).smul_const a).const_smul r).const_add z)).const_smul r⁻¹
    rwa [map_smul, inv_smul_smul₀ hr.1.ne', mul_comm, mul_smul] at this

theorem exists_cauchy (a : V) : ∃ E ∈ ops V, ∀ (f : SmoothFunctionRing V) z, ((∀ w : ℂ, f (z + w • a) = 0) → E f z = 0) ∧
    ((∀ w : ℂ, ‖w‖ = 1 → f (z + w • a) = 0) → E (db a f) z = f z) := by
  obtain ⟨E, o, h⟩ := pompeiu (fun r => hasDerivAt_const r (-(2 * π)⁻¹)) continuous_const a
  refine ⟨E, o, fun f z => ⟨(h f z).1, fun k => ?_⟩⟩
  have := (h f z).2
  simp [k, pi_pos.le, ← two_mul] at this
  rw [this]; field_simp

theorem exists_mean (a : V) : ∃ E ∈ ops V, ∀ (f : SmoothFunctionRing V) z, f z - E (db a f) z = (π : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, f (z + w • a) := by
  obtain ⟨E, o, h⟩ := pompeiu (χ := fun r => (r ^ 2 - 1) / (2 * π)) (χ' := fun r => π⁻¹ * r)
    (fun r => (((hasDerivAt_pow 2 r).sub_const 1).div_const _).congr_deriv (by ring)) (by fun_prop) a
  refine ⟨E, o, fun f z => ?_⟩
  rw [sub_eq_of_eq_add' ((h f z).2.trans (c := f z) (by simp [pi_pos.le, ← two_mul]; field_simp)).symm]
  simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul, Complex.ofReal_inv]
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    ← setIntegral_congr_set (μ := volume) (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero polarCoord.open_target.measurableSet (s := Ioo 0 1 ×ˢ Ioo (-π) π)
      (fun t h => ⟨h.1.1, h.2⟩) fun t h => by
        rw [indicator_of_notMem fun k => h.2 ⟨⟨h.1.1, lt_of_abs_lt (by simpa using k)⟩, h.1.2⟩, smul_zero]]
  refine congrArg _ (setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun t h => ?_)
  rw [indicator_of_mem (by simp [abs_of_pos h.1.1, h.1.2]), ← smul_assoc]
  simp [circleMap, Complex.exp_mul_I, mul_add]

variable (V) in
def null : Submodule ℂ (Module.End ℂ (SmoothFunctionRing V)) := .span ℂ {W | ∃ E ∈ ops V, ∃ v, W = E * db v}

theorem null_ops {W} (h : W ∈ null V) : W ∈ ops V :=
  (Submodule.span_le (p := (ops V).toSubmodule)).2 (by rintro _ ⟨E, o, v, rfl⟩; exact (ops V).mul_mem o (wd_ops _ _)) h

variable (V) in
def small : Submodule ℂ (Module.End ℂ (SmoothFunctionRing V)) where
  carrier := {T | ∀ η > 0, ∃ W ∈ null V, ∀ᶠ r in atTop, ∀ (f : SmoothFunctionRing V) z, ∀ B ≥ 0, (∀ y, ‖y‖ ≤ r → ‖f (z + y)‖ ≤ B) → ‖(T - W) f z‖ ≤ η * B}
  zero_mem' η h := ⟨0, zero_mem _, .of_forall fun _ _ _ B b _ => by simp; positivity⟩
  add_mem' a b η h := by
    obtain ⟨W, w, a⟩ := a _ (half_pos h)
    obtain ⟨X, x, b⟩ := b _ (half_pos h)
    refine ⟨_, add_mem w x, (a.and b).mono fun r h f z B b k => ?_⟩
    rw [add_sub_add_comm]; exact (norm_add_le_of_le (h.1 f z B b k) (h.2 f z B b k)).trans (by linarith)
  smul_mem' c T a η h := by
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt h ‖c‖
    obtain ⟨W, w, a⟩ := a δ d
    refine ⟨_, Submodule.smul_mem _ c w, a.mono fun r h f z B b k => ?_⟩
    grw [← smul_sub, LinearMap.smul_apply, SmoothFunctionRing.smul_apply, norm_mul, h f z B b k, ← mul_assoc, l.le]

theorem tr_small (a : V) : 1 - tr a ∈ small V := by
  intro η h
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (lt_min h one_pos) 4
  rw [lt_min_iff] at l
  obtain ⟨a, rfl⟩ : ∃ b, (δ : ℂ) • b = a := ⟨_, smul_inv_smul₀ (mod_cast d.ne') a⟩
  obtain ⟨E, o, hE⟩ := exists_mean a
  refine ⟨_, Submodule.subset_span ⟨_, mul_mem (sub_mem (one_mem _) (tr_ops ((δ : ℂ) • a))) o, a, rfl⟩,
    (eventually_ge_atTop (2 * ‖a‖)).mono fun r hr f z B b k => ?_⟩
  have key : ∀ c : ℂ, ‖c‖ ≤ δ → ‖(∫ w in ball (0 : ℂ) 1, f (z + c • a + w • a)) - ∫ w in ball (0 : ℂ) (1 - δ), f (z + w • a)‖ ≤ B * (2 * δ * π) := by
    intro c hc
    have := (measurePreserving_add_left volume c).setIntegral_preimage_emb (measurableEmbedding_addLeft c) (fun w => f (z + w • a)) (ball c 1)
    have s : ball 0 (1 - δ) ⊆ ball c 1 := ball_subset (by simpa)
    simp only [preimage_add_ball, sub_self, add_smul, ← add_assoc] at this
    rw [this, ← setIntegral_diff measurableSet_ball
      ((ContinuousOn.integrableOn_compact (isCompact_closedBall c 1) (by fun_prop)).mono_set ball_subset_closedBall) s]
    refine (norm_setIntegral_le_of_norm_le_const ((measure_mono diff_subset).trans_lt measure_ball_lt_top) fun w hw => k _ ?_).trans ?_
    · grw [← hr, norm_smul]; gcongr; linarith [norm_lt_of_mem_ball hw.1]
    · rw [measureReal_diff s measurableSet_ball measure_ball_lt_top.ne]
      gcongr
      simp [Measure.real, show 0 ≤ 1 - δ by linarith]; nlinarith [mul_pos pi_pos (mul_pos d d)]
  have := norm_sub_le_of_le (key 0 (by simp [d.le])) (key (-δ) (by simp [abs_of_pos d]))
  rw [sub_sub_sub_cancel_right, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] at this
  simp only [LinearMap.sub_apply, Module.End.mul_apply, SmoothFunctionRing.sub_apply, Module.End.one_apply, tr_apply]
  grw [sub_sub_sub_comm, hE, hE, ← mul_sub, norm_mul, this, ← l.1.le, norm_inv, Complex.norm_of_nonneg pi_pos.le]
  apply le_of_eq; field_simp; ring

variable {P : Per V} (hL : Submodule.span ℝ (P.L : Set V) = ⊤)
include hL

theorem neumann {u} (o : u ∈ ops V) {r : ℝ} (hu : ∀ (f : SmoothFunctionRing V) z, ∀ B ≥ 0, (∀ y, ‖y‖ ≤ r → ‖f (z + y)‖ ≤ B) → ‖u f z‖ ≤ 4⁻¹ * B)
    {f} (hf : f ∈ good P tr) : (u f = f → f = 0) ∧ ∃ F ∈ good P tr, F - u F = f := by
  obtain ⟨κ, k, l⟩ := exists_pos_mul_lt (log_pos one_lt_two) r
  have step : ∀ {f : SmoothFunctionRing V} {C}, (∀ z, ‖f z‖ ≤ C * exp (κ * ‖z‖)) → ∀ z, ‖u f z‖ ≤ C * 2⁻¹ * exp (κ * ‖z‖) := fun {f C} h z => by
    have c : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
    refine (hu f z (C * (exp (κ * ‖z‖) * 2)) (by positivity) fun y hy => ?_).trans (by linarith)
    grw [h, norm_add_le, hy, mul_add, mul_comm κ r, l.le, exp_add, exp_log two_pos]
  have geo : ∀ f ∈ good P tr, ∃ C ≥ 0, ∀ (n : ℕ) z, ‖(u ^ n) f z‖ ≤ C * 2⁻¹ ^ n * exp (κ * ‖z‖) := fun f hf =>
    (slow_of_good hL hf κ k).imp fun C h => ⟨h.1, fun n => by
      induction n with
      | zero => simpa using h.2
      | succ n ih => rw [pow_succ', pow_succ, ← mul_assoc]; exact step ih⟩
  have sg : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ n := summable_geometric_of_lt_one (by simp) (by norm_num)
  obtain ⟨F, hF⟩ := exists_sum (fun g : ℕ → SmoothFunctionRing V => ∃ f ∈ good P tr, ∀ n, g n = (u ^ n) f)
    (fun g ⟨f, h, e⟩ v => ⟨_, ops_good (pd_mem_ops v) h, fun n => by simp only [e, (pow_mem o n).1]⟩)
    (fun g ⟨f, h, e⟩ r => let ⟨C, c, h⟩ := geo f h
      ⟨_, (sg.mul_left C).mul_right (exp (κ * r)), .of_forall fun n z hz => by grw [e, h, hz]⟩) ⟨f, hf, fun _ => rfl⟩
  refine ⟨fun e => SmoothFunctionRing.ext fun z => ?_, F, ?_, SmoothFunctionRing.ext fun z => ?_⟩
  · simpa [Module.End.pow_apply, Function.iterate_fixed e, summable_const_iff] using (hF z).1.summable
  · exact IsRel.good (R := fun f F : SmoothFunctionRing V => ∀ z, HasSum (fun n : ℕ => (u ^ n) f z) (F z))
      ⟨fun F => by simp [summable_zero.hasSum_iff, SmoothFunctionRing.ext_iff, eq_comm], fun a b z => by simpa using (a z).add (b z),
        fun c _ _ a z => by simpa using (a z).mul_left c⟩ (fun a _ f F h z => by simpa [(pow_mem o _).2] using h (z - a)) (fun z => (hF z).1) hf
  obtain ⟨C, c, hC⟩ := geo f hf
  refine eq_of_norm_sub_le_zero (ge_of_tendsto' (sg.mul_left (4 * C * exp (κ * ‖z‖))).tendsto_atTop_zero fun n => ?_)
  have t : ∀ z, ‖(F - ∑ i ∈ .range n, (u ^ i) f) z‖ ≤ 2 * C * 2⁻¹ ^ n * exp (κ * ‖z‖) := fun z => by
    rw [SmoothFunctionRing.sub_apply, SmoothFunctionRing.sum_apply, norm_sub_rev]
    exact (norm_sub_le_of_geometric_bound_of_hasSum (r := 2⁻¹) (by norm_num) (fun n => (hC n z).trans_eq (mul_right_comm _ _ _)) (hF z).1 n).trans_eq (by ring)
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_sub_le_of_le (norm_sub_le_of_le (t z) (step t z)) (hC n z)).trans (by linarith))
  have := congr($(mul_neg_geom_sum u n) f z)
  simp at this ⊢
  linear_combination this

theorem exists_null {ν} (hν : ν ∈ P.kill) (one : (ν.sum fun _ c => c) = 1) :
    ∃ W ∈ null V, ∀ f ∈ good P tr, (W f = 0 → f = 0) ∧ ∃ g ∈ good P tr, W g = f := by
  have s : ∑ a ∈ ν.support, ν a • (1 - tr a) ∈ small V := sum_mem fun a _ => Submodule.smul_mem _ _ (tr_small a)
  rw [Finsupp.sum] at one
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, one, one_smul] at s
  obtain ⟨W, w, h⟩ := s 4⁻¹ (by simp)
  have N := fun f => neumann (f := f) hL (sub_mem (sub_mem (one_mem _) (cv_mem_ops ν)) (null_ops w)) h.exists.choose_spec
  simp only [LinearMap.sub_apply, Module.End.one_apply, sub_sub, sub_sub_cancel, sub_eq_self, LinearMap.add_apply] at N
  have c : Commute W (cv tr ν) := LinearMap.ext (operator_convolution_comm (null_ops w) ν)
  refine ⟨W, w, fun f hf => ?_⟩
  obtain ⟨r, e⟩ := mem_nil.1 (hf.2 ν hν)
  induction r generalizing f with
  | zero => exact ⟨fun _ => e, 0, zero_mem _, W.map_zero.trans e.symm⟩
  | succ r ih =>
    refine ⟨fun h => (N f hf).1 ?_, ?_⟩
    · rw [h, add_zero]; exact (ih _ (ops_good (cv_mem_ops ν) hf) e).1 (by rw [operator_convolution_comm (null_ops w), h, map_zero])
    obtain ⟨g, hg, rfl⟩ := (N f hf).2
    obtain ⟨g', hg', e'⟩ := (ih _ (ops_good (cv_mem_ops ν) hg) ((N _ (ops_good (pow_mem (cv_mem_ops ν) (r + 1)) hg)).1
      ((LinearMap.congr_fun (((Commute.refl _).add_left c).pow_right (r + 1)).eq g).trans e))).2
    exact ⟨g' + g, add_mem hg' hg, by rw [map_add, e']⟩

end ArtinSoluble.Z.K.DolbeaultComparison
