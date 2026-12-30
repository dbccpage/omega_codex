import Mathlib
open Polynomial Filter Topology
noncomputable section
namespace UniformisedCohomology
namespace SimpleRootContinuousBranch
variable {T : Type} [TopologicalSpace T]

def evalRingHom₂ (x : T) : C(T, ℂ) →+* ℂ := (ContinuousMap.evalAlgHom ℂ ℂ x).toRingHom
@[simp] lemma evalRingHom_apply₂ (x : T) (f : C(T, ℂ)) : evalRingHom₂ x f = f x := rfl

lemma eval_apply (F : C(T, ℂ)[X]) (α : C(T, ℂ)) (x : T) : (F.eval α) x = (F.map (evalRingHom₂ x)).eval (α x) := by
  rw [eval_map, ← evalRingHom_apply₂ x α, eval₂_at_apply, evalRingHom_apply₂]

def clampReal (ε r : ℝ) : ℝ := max (-ε) (min ε r)
def clampComplex (ε : ℝ) (w : ℂ) : ℂ := (clampReal ε w.re : ℂ) + (clampReal ε w.im : ℂ) * Complex.I

lemma continuous_clampComplex (ε : ℝ) : Continuous (clampComplex ε) := by
  unfold clampComplex clampReal; fun_prop

lemma clampReal_abs (ε r : ℝ) (h : 0 ≤ ε) : |clampReal ε r| ≤ ε := by
  unfold clampReal; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma norm_clampComplex (ε : ℝ) (h : 0 ≤ ε) (w : ℂ) : ‖clampComplex ε w‖ ≤ 2 * ε := by
  unfold clampComplex
  have h1 : ‖(clampReal ε w.re : ℂ)‖ ≤ ε := by rw [Complex.norm_real, Real.norm_eq_abs]; exact clampReal_abs ε _ h
  have h2 : ‖(clampReal ε w.im : ℂ) * Complex.I‖ ≤ ε := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact clampReal_abs ε _ h
  linarith [norm_add_le (clampReal ε w.re : ℂ) ((clampReal ε w.im : ℂ) * Complex.I)]

lemma clampReal_of (ε r : ℝ) (h : |r| < ε) : clampReal ε r = r := by
  unfold clampReal; rw [abs_lt] at h; rw [min_eq_right h.2.le, max_eq_right h.1.le]

lemma clampComplex_of (ε : ℝ) (w : ℂ) (h : ‖w‖ < ε) : clampComplex ε w = w := by
  unfold clampComplex
  rw [clampReal_of ε _ (lt_of_le_of_lt (Complex.abs_re_le_norm w) h),
    clampReal_of ε _ (lt_of_le_of_lt (Complex.abs_im_le_norm w) h)]
  exact Complex.re_add_im w

def clampFn (ε : ℝ) (t : T) (b : C(T, ℂ)) : C(T, ℂ) :=
  ⟨fun x => b t + clampComplex ε (b x - b t),
    continuous_const.add ((continuous_clampComplex ε).comp (b.continuous.sub continuous_const))⟩

lemma cl_apply (ε : ℝ) (t : T) (b : C(T, ℂ)) (x : T) : clampFn ε t b x = b t + clampComplex ε (b x - b t) := rfl

lemma clampComplex_zero (ε : ℝ) (hε : 0 ≤ ε) : clampComplex ε 0 = 0 := by
  have : clampReal ε 0 = 0 := by unfold clampReal; rw [min_eq_right hε, max_eq_right (neg_nonpos.2 hε)]
  simp [clampComplex, this]

lemma cl_zero (ε : ℝ) (hε : 0 ≤ ε) (t : T) : clampFn ε t 0 = 0 := by
  ext x; simp [cl_apply, clampComplex_zero ε hε]

lemma cl_self (ε : ℝ) (hε : 0 ≤ ε) (t : T) (b : C(T, ℂ)) : clampFn ε t b t = b t := by
  rw [cl_apply, sub_self, clampComplex_zero ε hε, add_zero]

def clampPoly (ε : ℝ) (t : T) (F : C(T, ℂ)[X]) : C(T, ℂ)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), monomial i (clampFn ε t (F.coeff i))

lemma clampPoly_coeff (ε : ℝ) (hε : 0 ≤ ε) (t : T) (F : C(T, ℂ)[X]) (i : ℕ) :
    (clampPoly ε t F).coeff i = clampFn ε t (F.coeff i) := by
  simp only [clampPoly, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), cl_zero ε hε]

lemma norm_eval_le (h : ℂ[X]) (N : ℕ) (c M : ℝ) (hd : h.natDegree ≤ N) (hc : ∀ i, ‖h.coeff i‖ ≤ c)
    (hM : 1 ≤ M) (z : ℂ) (hz : ‖z‖ ≤ M) : ‖h.eval z‖ ≤ c * (N + 1) * M ^ N := by
  rw [eval_eq_sum_range' (n := N + 1) (by omega)]
  calc ‖∑ i ∈ Finset.range (N + 1), h.coeff i * z ^ i‖ ≤ ∑ i ∈ Finset.range (N + 1), ‖h.coeff i * z ^ i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (N + 1), c * M ^ N := by
        apply Finset.sum_le_sum; intro i hi
        rw [norm_mul, norm_pow]
        have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have : ‖z‖ ^ i ≤ M ^ N :=
          (pow_le_pow_left₀ (norm_nonneg _) hz i).trans (pow_le_pow_right₀ hM hi')
        exact mul_le_mul (hc i) this (by positivity) ((norm_nonneg _).trans (hc i))
    _ = c * (N + 1) * M ^ N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma norm_deriv_coeff (h : ℂ[X]) (N : ℕ) (c : ℝ) (hd : h.natDegree ≤ N) (hc : ∀ i, ‖h.coeff i‖ ≤ c) (i : ℕ) :
    ‖(derivative h).coeff i‖ ≤ c * (N + 1) := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  rw [coeff_derivative]
  by_cases hz : h.coeff (i + 1) = 0
  · rw [hz, zero_mul, norm_zero]; positivity
  · have hi : i + 1 ≤ N := (le_natDegree_of_ne_zero hz).trans hd
    rw [norm_mul]
    refine mul_le_mul (hc _) ?_ (norm_nonneg _) c0
    have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    exact_mod_cast (by omega : i + 1 ≤ N + 1)

end SimpleRootContinuousBranch
variable {T : Type} [TopologicalSpace T]
open SimpleRootContinuousBranch in
theorem cont_root [CompactSpace T] (F : C(T, ℂ)[X]) (t : T) (a₀ : ℂ)
    (h₀ : (F.map (evalRingHom₂ t)).eval a₀ = 0) (h₁ : (derivative (F.map (evalRingHom₂ t))).eval a₀ ≠ 0) :
    ∃ α : C(T, ℂ), α t = a₀ ∧ ∀ᶠ x in 𝓝 t, (F.eval α) x = 0 := by
  set p := F.map (evalRingHom₂ t) with hp
  set lam := (derivative p).eval a₀ with hlam
  set N := F.natDegree with hN
  set M : ℝ := ‖a₀‖ + 1 with hM
  have hl : 0 < ‖lam‖ := norm_pos_iff.2 h₁
  have hM1 : 1 ≤ M := by rw [hM]; linarith [norm_nonneg a₀]
  have hMN : 0 < M ^ N := pow_pos (by linarith) N
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 ((derivative p).continuous.continuousAt (x := a₀))
    (‖lam‖ / 4) (by positivity)
  set ρ : ℝ := min (δ / 2) 1 with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρδ : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set ε : ℝ := ‖lam‖ * ρ / (8 * ((N : ℝ) + 1) ^ 2 * M ^ N) with hεdef
  have hε : 0 < ε := by positivity
  have key1 : 2 * ε * ((N : ℝ) + 1) * ((N : ℝ) + 1) * M ^ N = ‖lam‖ * ρ / 4 := by
    rw [hεdef]; field_simp; ring
  set G := clampPoly ε t F with hG
  let q : T → ℂ[X] := fun x => G.map (evalRingHom₂ x)
  let e : T → ℂ[X] := fun x => q x - p
  have qe : ∀ x, q x = p + e x := fun x => by simp [e]
  have e_coeff : ∀ x i, ‖(e x).coeff i‖ ≤ 2 * ε := by
    intro x i
    simp only [e, q, coeff_sub, coeff_map, evalRingHom_apply₂, hp, hG, clampPoly_coeff ε hε.le, cl_apply]
    rw [add_sub_cancel_left]; exact norm_clampComplex ε hε.le _
  have e_deg : ∀ x, (e x).natDegree ≤ N := by
    intro x; rw [natDegree_le_iff_coeff_eq_zero]; intro i hi
    simp only [e, q, coeff_sub, coeff_map, evalRingHom_apply₂, hp, hG, clampPoly_coeff ε hε.le,
      coeff_eq_zero_of_natDegree_lt hi, cl_zero ε hε.le]
    simp
  have qt : q t = p := by
    ext i; simp only [q, hp, hG, coeff_map, evalRingHom_apply₂, clampPoly_coeff ε hε.le, cl_self ε hε.le]
  have bM : ∀ ζ : ℂ, ‖ζ - a₀‖ ≤ ρ → ‖ζ‖ ≤ M := fun ζ hζ => by
    have := norm_le_norm_add_norm_sub' ζ a₀
    rw [hM]; linarith
  have dbound : ∀ x (ζ : ℂ), ‖ζ - a₀‖ ≤ ρ → ‖1 - (derivative (q x)).eval ζ / lam‖ ≤ 1 / 2 := by
    intro x ζ hζ
    have h1 : ‖(derivative p).eval ζ - lam‖ < ‖lam‖ / 4 := by
      have := hδ' (x := ζ) (by rw [dist_eq_norm]; linarith)
      rwa [dist_eq_norm] at this
    have h2 : ‖(derivative (e x)).eval ζ‖ ≤ ‖lam‖ * ρ / 4 := by
      have := norm_eval_le (derivative (e x)) N (2 * ε * ((N : ℝ) + 1)) M
        ((natDegree_derivative_le _).trans (by have := e_deg x; omega))
        (norm_deriv_coeff _ N _ (e_deg x) (e_coeff x)) hM1 ζ (bM ζ hζ)
      rw [← key1]; linarith
    have h3 : ‖lam - (derivative (q x)).eval ζ‖ ≤ ‖lam‖ / 2 := by
      rw [qe, derivative_add, eval_add]
      have : lam - ((derivative p).eval ζ + (derivative (e x)).eval ζ) =
        -((derivative p).eval ζ - lam) - (derivative (e x)).eval ζ := by ring
      rw [this]
      have h4 := norm_sub_le (-((derivative p).eval ζ - lam)) ((derivative (e x)).eval ζ)
      rw [norm_neg] at h4
      nlinarith
    have : 1 - (derivative (q x)).eval ζ / lam = (lam - (derivative (q x)).eval ζ) / lam := by
      field_simp
    rw [this, norm_div, div_le_iff₀ hl]; linarith
  let g : T → ℂ → ℂ := fun x z => z - (q x).eval z / lam
  have contr : ∀ x (z w : ℂ), ‖z - a₀‖ ≤ ρ → ‖w - a₀‖ ≤ ρ → ‖g x z - g x w‖ ≤ 1 / 2 * ‖z - w‖ := by
    intro x z w hz hw
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g x)
      (f' := fun ζ => 1 - (derivative (q x)).eval ζ / lam) (s := Metric.closedBall a₀ ρ) ?_ ?_
      (convex_closedBall a₀ ρ) ?_ ?_
    · intro ζ _
      exact ((hasDerivAt_id' ζ).sub (((q x).hasDerivAt ζ).div_const lam)).hasDerivWithinAt
    · intro ζ hζ; rw [Metric.mem_closedBall, dist_eq_norm] at hζ; exact dbound x ζ hζ
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hw
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hz
  have maps : ∀ x (z : ℂ), ‖z - a₀‖ ≤ ρ → ‖g x z - a₀‖ ≤ ρ := by
    intro x z hz
    have e1 : g x a₀ - a₀ = -((e x).eval a₀ / lam) := by
      simp only [g]; rw [qe, eval_add, h₀]; ring
    have e2 : ‖(e x).eval a₀‖ ≤ ‖lam‖ * ρ / 4 := by
      have := norm_eval_le (e x) N (2 * ε) M (e_deg x) (e_coeff x) hM1 a₀ (by rw [hM]; linarith)
      have h5 : 2 * ε * ((N : ℝ) + 1) * M ^ N ≤ 2 * ε * ((N : ℝ) + 1) * ((N : ℝ) + 1) * M ^ N := by
        have : (0 : ℝ) ≤ 2 * ε * ((N : ℝ) + 1) * M ^ N := by positivity
        nlinarith
      linarith
    have e3 : ‖g x a₀ - a₀‖ ≤ ρ / 4 := by
      rw [e1, norm_neg, norm_div, div_le_iff₀ hl]; linarith
    have e4 := contr x z a₀ hz (by simp; exact hρ.le)
    have : g x z - a₀ = (g x z - g x a₀) + (g x a₀ - a₀) := by ring
    rw [this]; linarith [norm_add_le (g x z - g x a₀) (g x a₀ - a₀)]
  let Φ : C(T, ℂ) → C(T, ℂ) := fun α => α - G.eval α * ContinuousMap.const T lam⁻¹
  have Φa : ∀ α x, Φ α x = g x (α x) := by
    intro α x; simp only [Φ, g, q, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
      ContinuousMap.const_apply, eval_apply, div_eq_mul_inv]
  set S := Metric.closedBall (ContinuousMap.const T a₀) ρ with hS
  have memS : ∀ α : C(T, ℂ), α ∈ S ↔ ∀ x, ‖α x - a₀‖ ≤ ρ := by
    intro α; rw [hS, Metric.mem_closedBall, dist_eq_norm, ContinuousMap.norm_le _ hρ.le]; simp
  have hsf : Set.MapsTo Φ S S := by
    intro α hα; rw [memS] at hα ⊢; intro x; rw [Φa]; exact maps x _ (hα x)
  have hcon : ContractingWith (2⁻¹ : NNReal) (hsf.restrict Φ S S) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_ofNat]
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    rw [ContinuousMap.sub_apply, Φa, Φa]
    have ha := (memS _).1 a.2 x; have hb := (memS _).1 b.2 x
    have := contr x _ _ ha hb
    have h6 := ContinuousMap.norm_coe_le_norm ((a : C(T, ℂ)) - (b : C(T, ℂ))) x
    rw [ContinuousMap.sub_apply] at h6
    linarith
  have c0 : ContinuousMap.const T a₀ ∈ S := Metric.mem_closedBall_self hρ.le
  set α := ContractingWith.efixedPoint' Φ (Metric.isClosed_closedBall.isComplete) hsf hcon _ c0
    (edist_ne_top _ _) with hα
  have hfix : Φ α = α := ContractingWith.efixedPoint_isFixedPt' _ hsf hcon c0 _
  have hmem : α ∈ S := ContractingWith.efixedPoint_mem' _ hsf hcon c0 _
  have root : ∀ x, (G.eval α) x = 0 := by
    intro x
    have := DFunLike.congr_fun hfix x
    simp only [Φ, ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply] at this
    have h7 : (G.eval α) x * lam⁻¹ = 0 := by linear_combination -this
    rcases mul_eq_zero.1 h7 with h | h
    · exact h
    · exact absurd h (inv_ne_zero h₁)
  refine ⟨α, ?_, ?_⟩
  · have f1 : g t (α t) = α t := by rw [← Φa, hfix]
    have f2 : g t a₀ = a₀ := by simp only [g]; rw [qt, h₀, zero_div, sub_zero]
    have := contr t (α t) a₀ ((memS α).1 hmem t) (by simp; exact hρ.le)
    rw [f1, f2] at this
    have : ‖α t - a₀‖ = 0 := by linarith [norm_nonneg (α t - a₀)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · have ev : ∀ᶠ x in 𝓝 t, ∀ i ∈ Finset.range (N + 1), ‖F.coeff i x - F.coeff i t‖ < ε := by
      refine (Filter.eventually_all_finset _).2 fun i _ => ?_
      have := Metric.tendsto_nhds.1 ((F.coeff i).continuous.tendsto t) ε hε
      simpa [dist_eq_norm] using this
    filter_upwards [ev] with x hx
    have qx : q x = F.map (evalRingHom₂ x) := by
      ext i
      simp only [q, hG, coeff_map, evalRingHom_apply₂, clampPoly_coeff ε hε.le, cl_apply]
      by_cases hi : i ≤ N
      · rw [clampComplex_of ε _ (hx i (Finset.mem_range.2 (by omega))), add_sub_cancel]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [clampComplex_zero ε hε.le]
    rw [eval_apply, ← qx]
    have := root x; rwa [eval_apply] at this
end UniformisedCohomology
