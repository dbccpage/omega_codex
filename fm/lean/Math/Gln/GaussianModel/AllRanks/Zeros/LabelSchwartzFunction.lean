import Gln.GaussianModel.AllRanks.Zeros.LabelSpace
import Gln.GaussianModel.AllRanks.TestFunctions.SchwartzSeminorms

noncomputable section
namespace Grand.Jet
open Filter Topology Schwartz Metric
open scoped SchwartzMap ContDiff
variable {V X B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B] {r j : ℕ}

theorem hasFDerivAt_of_eval {F : X → Jet r V} {F' : X → X →L[ℝ] Jet r V} (c : Continuous F')
    (h : ∀ g x v (s : ℝ), HasDerivAt (fun s : ℝ => F (x + s • v) g) (F' (x + s • v) v g) s) (x) : HasFDerivAt F (F' x) x := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (.of_bound fun ε p => ?_)
  obtain ⟨δ, q, l⟩ := Metric.continuous_iff.1 c x ε p
  filter_upwards [ball_mem_nhds 0 q] with v hv
  have i : Continuous fun s : ℝ => F' (x + s • v) v := by fun_prop
  have e : F (x + v) - F x = ∫ s in (0 : ℝ)..1, F' (x + s • v) v := ext fun g => by
    refine .trans ?_ ((eval (r := r) g).intervalIntegral_comp_comm (μ := MeasureTheory.volume) (i.intervalIntegrable 0 1))
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h g x v s) (((eval g).continuous.comp i).intervalIntegrable 0 1)).symm
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun s => F' (x + s • v) v - F' x v) (C := ε * ‖v‖) fun s m => by
    refine (F' (x + s • v) - F' x).le_of_opNorm_le (dist_eq_norm (F' _) _ ▸ (l _ ?_).le) v
    rw [Set.uIoc_of_le zero_le_one] at m
    simpa [norm_smul, abs_of_pos m.1] using (mul_le_of_le_one_left (norm_nonneg v) m.2).trans_lt (mem_ball_zero_iff.1 hv)
  simpa [intervalIntegral.integral_sub (i.intervalIntegrable 0 1), e] using this

theorem iteratedFDeriv_slice (k : 𝓢(V × X, ℂ)) (x g) :
    iteratedFDeriv ℝ j (fun g => k (g, x)) g = (iteratedFDeriv ℝ j k (g, x)).compContinuousLinearMap fun _ => .inl ℝ V X := by
  have := (ContinuousLinearMap.inl ℝ V X).iteratedFDeriv_comp_right (f := fun p => k (p + (0, x))) (n := j) ((k.smooth j).comp (by fun_prop)) g le_rfl
  rw [iteratedFDeriv_comp_add_right] at this
  convert this using 3 <;> simp

theorem norm_comp_inl (m : (V × X) [×j]→L[ℝ] ℂ) : ‖m.compContinuousLinearMap fun _ => .inl ℝ V X‖ ≤ ‖m‖ :=
  m.norm_compContinuous_linearIsometry_le fun _ => .inl ℝ V X

variable (r) in
def slice (k : 𝓢(V × X, ℂ)) (x : X) : Jet r V := mk (fun g => k (g, x)) ((k.smooth r).comp (by fun_prop))
  fun j l g => iteratedFDeriv_slice k x g ▸ (norm_comp_inl _).trans ((decays k r).bound.le j l _)

@[simp] theorem coe_slice (k : 𝓢(V × X, ℂ)) (x) : ⇑(slice r k x) = fun g => k (g, x) := rfl

theorem slice_decays (k : 𝓢(V × X, ℂ)) (a : ℕ) (x) : ‖x‖ ^ a * ‖slice r k x‖ ≤ size (a + r) k := by
  have : ‖slice r k x‖ ≤ size (a + r) k / (1 + ‖x‖) ^ (a + r) := norm_le fun j l g => by
    rw [coe_slice, iteratedFDeriv_slice]
    refine ((norm_comp_inl _).trans ((decays k (a + r)).le j (by omega) _)).trans ?_
    gcongr; exacts [size_nonneg .., norm_snd_le (g, x)]
  refine le_trans ?_ ((le_div_iff₀' (by positivity)).1 this)
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg x) (by simp) a).trans (pow_le_pow_right₀ (by simp) (by omega))) (norm_nonneg _)

theorem continuous_slice (k : 𝓢(V × X, ℂ)) : Continuous (slice r k) := by
  refine (LipschitzWith.of_dist_le' (K := size (r + 1) k) fun x y => ?_).continuous
  simp only [dist_eq_norm]
  refine norm_le fun j l g => ?_
  rw [coe_sub, iteratedFDeriv_sub ((slice r k x).contDiff.of_le (mod_cast l)) ((slice r k y).contDiff.of_le (mod_cast l))]
  simp only [Pi.sub_apply, coe_slice, iteratedFDeriv_slice]
  refine (norm_comp_inl (iteratedFDeriv ℝ j k (g, x) - iteratedFDeriv ℝ j k (g, y))).trans ?_
  simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le (x := (g, y)) (y := (g, x))
    (fun p _ => (k.smooth (j + 1 : ℕ)).differentiable_iteratedFDeriv (m := j) (mod_cast j.lt_succ_self) p)
    (fun p _ => norm_fderiv_iteratedFDeriv.trans_le ((decays k (r + 1)).bound.le _ (by omega) p)) trivial trivial

variable [FiniteDimensional ℝ X]

theorem exists_hasFDerivAt_slice (k : 𝓢(V × X, ℂ)) (x) : ∃ L, HasFDerivAt (𝕜 := ℝ) (slice r k) L x ∧ ∀ v, L v = slice r (LineDeriv.lineDerivOp ((0 : V), v) k) x := by
  let F (x : X) : X →L[ℝ] Jet r V := LinearMap.toContinuousLinearMap ⟨⟨fun v => slice r (LineDeriv.lineDerivOp ((0 : V), v) k) x,
    fun v w => ext fun g => (fderiv ℝ k (g, x) ∘L .inr ℝ V X).map_add v w⟩,
    fun c v => ext fun g => ((fderiv ℝ k (g, x) ∘L .inr ℝ V X).map_smul c v).trans Complex.real_smul⟩
  refine ⟨F x, hasFDerivAt_of_eval (continuous_clm_apply.2 fun v => continuous_slice _) (fun g x v s => ?_) x, fun _ => rfl⟩
  exact k.differentiableAt.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s g).prodMk (by simpa using ((hasDerivAt_id' s).smul_const v).const_add x))

theorem schwartz_of_family {ι : Type} (F : ι → X → B) (d : ∀ i, Differentiable ℝ (F i)) (c : ∀ i v, ∃ i', ∀ x, fderiv ℝ (F i) x v = F i' x)
    (b : ∀ i (a : ℕ), ∃ C, ∀ x, ‖x‖ ^ a * ‖F i x‖ ≤ C) (i) : ∃ f : 𝓢(X, B), ⇑f = F i := by
  suffices ∀ n : ℕ, ContDiff ℝ n (F i) ∧ ∀ a : ℕ, ∃ C, ∀ x, ‖x‖ ^ a * ‖iteratedFDeriv ℝ n (F i) x‖ ≤ C from
    ⟨⟨F i, contDiff_infty.2 fun n => (this n).1, fun a n => (this n).2 a⟩, rfl⟩
  intro n
  induction n generalizing i with
  | zero => exact ⟨contDiff_zero.2 (d i).continuous, by simpa using b i⟩
  | succ n ih =>
    let v := Module.finBasis ℝ X
    choose i' c using fun p => c i (v p)
    let L (p) : B →L[ℝ] X →L[ℝ] B := .smulRightL ℝ X B (LinearMap.toContinuousLinearMap (v.coord p))
    have e : fderiv ℝ (F i) = fun x => ∑ p, (L p ∘ F (i' p)) x := funext fun x => ContinuousLinearMap.coe_injective (v.ext fun p => by
      simp [L, c, Finsupp.single_apply])
    have s (p) := (L p).contDiff.comp (ih (i' p)).1
    refine ⟨(contDiff_succ_iff_fderiv (n := n)).2 ⟨d i, by simp, e ▸ .sum fun p _ => s p⟩, fun a => ?_⟩
    choose C l using fun p => (ih (i' p)).2 a
    refine ⟨∑ p, ‖L p‖ * C p, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_sum fun p _ => s p, Finset.sum_apply]
    grw [norm_sum_le, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    grw [(L p).norm_iteratedFDeriv_comp_left (ih (i' p)).1.contDiffAt le_rfl, mul_left_comm, l]

variable (r) in
theorem exists_curry (k : 𝓢(V × X, ℂ)) : ∃ f : 𝓢(X, Jet r V), ⇑f = slice r k := by
  choose L d e using exists_hasFDerivAt_slice (V := V) (X := X) (r := r)
  exact schwartz_of_family (slice r) (fun k x => (d k x).differentiableAt) (fun k v => ⟨_, fun x => (d k x).fderiv ▸ e k x v⟩) (fun k a => ⟨_, slice_decays k a⟩) k

variable (X) in
def bump : ContDiffBump (1 : X →L[ℝ] X) := ⟨1 / 2, 2 / 3, by norm_num, by norm_num⟩

omit [FiniteDimensional ℝ X] in
theorem exists_tensor (b : 𝓢(V, ℝ)) (Φ : 𝓢(X, ℂ)) : ∃ k : 𝓢(V × X, ℂ), ∀ p, k p = b p.1 • Φ p.2 := by
  refine ⟨ofDecays (fun p => b p.1 • Φ p.2) fun k => ⟨2 ^ k * size k b * size k Φ, ?_⟩, fun _ => rfl⟩
  refine (((decays b k).comp (.fst ℝ V X) le_rfl (ContinuousLinearMap.norm_fst_le ..)).smul
    ((decays Φ k).comp (.snd ℝ V X) le_rfl (ContinuousLinearMap.norm_snd_le ..))).decays fun p => ?_
  have a := size_nonneg k b
  have c := size_nonneg k Φ
  have : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ := max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  grw [show 1 + ‖p‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) by nlinarith [norm_nonneg p.1, norm_nonneg p.2]]
  simp only [one_pow, one_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mul_pow]
  exact le_of_eq (by field_simp)

variable (r) in
theorem exists_spread (Φ : 𝓢(X, ℂ)) : ∃ F : 𝓢(X, Jet r (X →L[ℝ] X)), ∀ x h, F x h = bump X h • Φ (h x) := by
  obtain ⟨k, e⟩ := exists_tensor ((bump X).hasCompactSupport.toSchwartzMap (bump X).contDiff) Φ
  let b : ContDiffBump (1 : X →L[ℝ] X) := ⟨2 / 3, 3 / 4, by norm_num, by norm_num⟩
  have f := (ContinuousLinearMap.fst ℝ (X →L[ℝ] X) X).hasTemperateGrowth
  have s := (ContinuousLinearMap.snd ℝ (X →L[ℝ] X) X).hasTemperateGrowth
  have t : Function.HasTemperateGrowth fun p : (X →L[ℝ] X) × X => (p.1, p.2 + b p.1 • (p.1 p.2 - p.2)) := by
    have := s.add (((b.hasCompactSupport.hasTemperateGrowth b.contDiff).comp f).smul (((ContinuousLinearMap.id ℝ (X →L[ℝ] X)).bilinear_hasTemperateGrowth f s).sub s))
    convert ((ContinuousLinearMap.inl ℝ _ X).hasTemperateGrowth.comp f).add ((ContinuousLinearMap.inr ℝ (X →L[ℝ] X) X).hasTemperateGrowth.comp this) using 2
    simp
  obtain ⟨F, c⟩ := exists_curry r (SchwartzMap.compCLM ℝ t ⟨1, 4, fun ⟨h, x⟩ => by
    have : ‖b h • (h x - x)‖ ≤ 3 / 4 * ‖x‖ := by
      rcases le_total (3 / 4) (dist h 1) with l | l
      · simp [b.zero_of_le_dist l]
      · grw [norm_smul, Real.norm_of_nonneg b.nonneg, b.le_one, one_mul]
        exact (h - 1).le_of_opNorm_le (dist_eq_norm h 1 ▸ l) x
    have a := norm_le_add_norm_add x (b h • (h x - x))
    simp only [Prod.norm_mk, pow_one]
    refine max_le ?_ ?_ <;> linarith [le_max_left ‖h‖ ‖x + b h • (h x - x)‖, le_max_right ‖h‖ ‖x + b h • (h x - x)‖, norm_nonneg h]⟩ k)
  refine ⟨F, fun x h => ?_⟩
  rcases le_total (2 / 3) (dist h 1) with l | l
  · simp [c, e, (bump X).zero_of_le_dist l]
  · simp [c, e, b.one_of_mem_closedBall l]

variable (r) in
def spread (Φ : 𝓢(X, ℂ)) : 𝓢(X, Jet r (X →L[ℝ] X)) := (exists_spread r Φ).choose

theorem spread_apply (Φ : 𝓢(X, ℂ)) (x h) : spread r Φ x h = bump X h • Φ (h x) := (exists_spread r Φ).choose_spec x h

end Grand.Jet
