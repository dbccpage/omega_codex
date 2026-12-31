import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Pairs.DualSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.LaurentCoefficients
import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open Filter Complex Polynomial
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
open GeneralLinearForms.Proofs₂.RationalityComposition (an dP dX)
open GeneralLinearForms.Proofs₂.LocalIntertwiningPairs (qc nrm small occ)
open GeneralLinearForms.AdaptedFunctions

variable {Q₀ : ℝ}

theorem dx (hq : 1 < Q₀) (ζ : ℂ) : Differentiable ℂ fun s : ℂ => ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2)) :=
  ((dX hq).comp (differentiable_id.sub_const (1 / 2 : ℂ))).const_mul ζ

theorem x0 (hq : 1 < Q₀) {ζ : ℂ} (hζ : ζ ≠ 0) (z : ℂ) : ζ * (Q₀ : ℂ) ^ z ≠ 0 := mul_ne_zero hζ (by rw [Ne, cpow_eq_zero_iff]; exact fun h => qc hq h.1)

theorem glob (hq : 1 < Q₀) (ζ : ℂ) (hζ : ζ ≠ 0) (E E₃ Λ : ℂ → ℂ) (dE : Differentiable ℂ E) (dE3 : Differentiable ℂ E₃) (T : ℂ[X]) (N : ℕ) (K₀ : ℂ) (σ : ℝ)
    (hΛ : ∀ x : ℂ, x ≠ 0 → x ^ N * Λ x⁻¹ = T.eval x) (L : ∀ s : ℂ, σ < s.re → K₀ * E (1 - s) = Λ (ζ⁻¹ * (Q₀ : ℂ) ^ (-(s - 1 / 2))) * E₃ (1 - s)) (u : ℂ) :
    (ζ * (Q₀ : ℂ) ^ (-(u - 1 / 2))) ^ N * K₀ * E u = T.eval (ζ * (Q₀ : ℂ) ^ (-(u - 1 / 2))) * E₃ u := by
  have d1 : Differentiable ℂ fun u : ℂ => (ζ * (Q₀ : ℂ) ^ (-(u - 1 / 2))) ^ N * K₀ * E u := (((dx hq ζ).pow N).mul_const _).mul dE
  have d2 : Differentiable ℂ fun u : ℂ => T.eval (ζ * (Q₀ : ℂ) ^ (-(u - 1 / 2))) * E₃ u := (T.differentiable.comp (dx hq ζ)).mul dE3
  have e := (an d1).eq_of_eventuallyEq (an d2) (z₀ := ((-σ : ℝ) : ℂ)) (by
    have ho : IsOpen {u : ℂ | u.re < 1 - σ} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [ho.mem_nhds (show (((-σ : ℝ) : ℂ)).re < 1 - σ by simp)] with u hu
    have hu' : u.re < 1 - σ := hu
    have l := L (1 - u) (by simp only [sub_re, one_re]; linarith)
    have e1 : ζ⁻¹ * (Q₀ : ℂ) ^ (-((1 - u) - 1 / 2)) = (ζ * (Q₀ : ℂ) ^ (-(u - 1 / 2)))⁻¹ := by
      rw [mul_inv, ← cpow_neg]; congr 2; ring
    rw [sub_sub_cancel, e1] at l
    show _ * K₀ * E u = T.eval _ * E₃ u
    rw [← hΛ _ (x0 hq hζ _), mul_assoc, l, mul_assoc])
  exact congrFun e u

theorem loc (hq : 1 < Q₀) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (E G : ℂ → ℂ) (dE : Differentiable ℂ E) (n1 : E ≠ 0) (ρ σ : ℝ) (hρ : 0 < ρ) (cG : ContinuousOn G (Metric.ball 0 ρ))
    (h : ∀ s : ℂ, σ < s.re → ‖ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2))‖ < ρ → G (ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2))) * E s = 0) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ' → G x = 0 := by
  have hq0 : (0 : ℝ) < Q₀ := by linarith
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  refine ⟨min ρ (Q₀ ^ (-(σ - 1 / 2))), lt_min hρ (Real.rpow_pos_of_pos hq0 _), min_le_left _ _, fun x hx hxn => ?_⟩
  obtain ⟨s₀, hs₀⟩ := occ hq (x / ζ) (div_ne_zero hx hζ0)
  have hxs : ζ * (Q₀ : ℂ) ^ (-(s₀ - 1 / 2)) = x := by rw [hs₀]; field_simp
  have hre : σ < s₀.re := by
    have h1 : ‖x‖ = Q₀ ^ (-(s₀.re - 1 / 2)) := by
      rw [← hxs, norm_mul, hζ, one_mul, nrm hq]; congr 1; simp
    have h2 := lt_of_lt_of_le hxn (min_le_right _ _)
    rw [h1, Real.rpow_lt_rpow_left_iff hq] at h2
    linarith
  set xs : ℂ → ℂ := fun s => ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2)) with hxsd
  have cxs : Continuous xs := (dx hq ζ).continuous
  have hb : xs s₀ ∈ Metric.ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]; show ‖ζ * (Q₀ : ℂ) ^ (-(s₀ - 1 / 2))‖ < ρ
    rw [hxs]; exact lt_of_lt_of_le hxn (min_le_left _ _)
  have c1 : ContinuousAt (fun s => G (xs s)) s₀ :=
    ContinuousAt.comp (f := xs) (g := G) (cG.continuousAt (Metric.isOpen_ball.mem_nhds hb)) cxs.continuousAt
  have ev : ∀ᶠ s in 𝓝[≠] s₀, G (xs s) = 0 := by
    have e1 : ∀ᶠ s in 𝓝[≠] s₀, E s ≠ 0 := by
      rcases ((an dE) s₀ (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exact absurd ((an dE).eq_of_eventuallyEq (an (differentiable_const (0 : ℂ))) h) n1
      · exact h
    have e2 : ∀ᶠ s in 𝓝[≠] s₀, σ < s.re ∧ xs s ∈ Metric.ball (0 : ℂ) ρ :=
      nhdsWithin_le_nhds (Filter.Eventually.and (p := fun s : ℂ => σ < s.re) (q := fun s => xs s ∈ Metric.ball (0 : ℂ) ρ)
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre) (cxs.continuousAt (Metric.isOpen_ball.mem_nhds hb)))
    filter_upwards [e1, e2] with s h1 h2
    exact (mul_eq_zero.1 (h s h2.1 (mem_ball_zero_iff.1 h2.2))).resolve_right h1
  have g0 : G (xs s₀) = 0 :=
    tendsto_nhds_unique (c1.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (ev.mono fun s h => h.symm))
  rw [← hxs]; exact g0

theorem exists_polynomial_of_laurent_finite (c : ℤ → ℂ) (N : ℕ) (h : ∀ j : ℤ, c j ≠ 0 → |j| ≤ N) : ∃ T : ℂ[X], ∀ x : ℂ, x ≠ 0 → x ^ N * ∑' j : ℤ, c j * x⁻¹ ^ j = T.eval x := by
  refine ⟨∑ j ∈ Finset.Icc (-(N : ℤ)) N, C (c j) * X ^ ((N : ℤ) - j).toNat, fun x hx => ?_⟩
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) (fun j hj => by
    have : c j = 0 := by
      by_contra hn
      exact hj (Finset.mem_Icc.2 (abs_le.1 (h j hn)))
    rw [this, zero_mul]), Finset.mul_sum, eval_finset_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := (Finset.mem_Icc.1 hj).2
  rw [eval_mul, eval_C, eval_pow, eval_X, ← zpow_natCast x (_ : ℤ).toNat, Int.toNat_of_nonneg (by omega), zpow_sub₀ hx, zpow_natCast, inv_zpow, div_eq_mul_inv]
  ring

theorem red (P Q : ℂ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ z : ℂ, z ≠ 0 → 0 < (P.rootMultiplicity z⁻¹ : ℤ) - Q.rootMultiplicity z⁻¹ → ‖z‖ ≤ 1) :
    ∃ (g P₂ Q₁ : ℂ[X]) (a : ℕ), g ≠ 0 ∧ P = g * (X ^ a * P₂) ∧ Q = g * Q₁ ∧ ∀ x : ℂ, ‖x‖ < 1 → P₂.eval x ≠ 0 := by
  have hg : EuclideanDomain.gcd P Q ≠ 0 := fun e => hP (EuclideanDomain.gcd_eq_zero_iff.1 e).1
  obtain ⟨P₁, h1⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q₁, h2⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hb := EuclideanDomain.gcd_eq_gcd_ab P Q
  generalize EuclideanDomain.gcdA P Q = A at hb
  generalize EuclideanDomain.gcdB P Q = B at hb
  generalize EuclideanDomain.gcd P Q = g at *
  have hP1 : P₁ ≠ 0 := fun e => hP (by rw [h1, e, mul_zero])
  have hQ1 : Q₁ ≠ 0 := fun e => hQ (by rw [h2, e, mul_zero])
  have hc : P₁ * A + Q₁ * B = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_one]; conv_rhs => rw [hb, h1, h2]
    ring
  obtain ⟨P₂, e, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P₁ hP1 0
  refine ⟨g, P₂, Q₁, P₁.rootMultiplicity 0, hg, ?_, h2, fun x hx hz => ?_⟩
  · have e' : P₁ = X ^ P₁.rootMultiplicity 0 * P₂ := by simpa using e
    rw [← e']; exact h1
  have hx0 : x ≠ 0 := fun e0 => hn (by subst e0; exact dvd_iff_isRoot.2 hz)
  have r1 : P₁.IsRoot x := by rw [e]; simp [IsRoot.def, hz]
  have r2 : ¬ Q₁.IsRoot x := fun r => by
    have := congrArg (eval x) hc
    simp [r1.eq_zero, r.eq_zero] at this
  have := h x⁻¹ (inv_ne_zero hx0) (by
    rw [inv_inv, h1, h2, rootMultiplicity_mul (mul_ne_zero hg hP1), rootMultiplicity_mul (mul_ne_zero hg hQ1), rootMultiplicity_eq_zero r2]
    have := (rootMultiplicity_pos hP1).2 r1
    push_cast; omega)
  rw [norm_inv, inv_le_one₀ (norm_pos_iff.2 hx0)] at this
  linarith

theorem ev0 (r : ℝ) (hr : 0 < r) (a : ℤ → ℂ) (K : ℕ) (h0 : ∀ j : ℤ, j < -(K : ℤ) → a j = 0) (ρ : ℝ) (hρ : 0 < ρ) (hs : ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν : ℕ => a ((ν : ℤ) - K) * x ^ ν)
    (P Q T : ℂ[X]) (N : ℕ) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ z : ℂ, z ≠ 0 → 0 < (P.rootMultiplicity z⁻¹ : ℤ) - Q.rootMultiplicity z⁻¹ → ‖z‖ ≤ 1)
    (hrel : ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → ((x ^ K)⁻¹ * ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν) * P.eval (x / r) * x ^ N = Q.eval (x / r) * T.eval x) : EventuallyRecurrentNoZeroInDisc r a := by
  obtain ⟨g, P₂, Q₁, n, hg, rfl, rfl, hz⟩ := red P Q hP hQ h
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨ρ1, hρ1, hoff⟩ := GeneralLinearForms.Proofs₂.LocalIntertwiningSeries.off_fin (g.roots.toFinset.image fun x => x * r)
  set P₃ := P₂.comp (C (r : ℂ)⁻¹ * X) with hP3
  set T₃ := C ((r : ℂ) ^ n) * Q₁.comp (C (r : ℂ)⁻¹ * X) * T with hT3
  have e3 : ∀ x, P₃.eval x = P₂.eval (x / r) := fun x => by rw [hP3, eval_comp]; simp [div_eq_inv_mul]
  have H := GeneralLinearForms.Proofs₂.LocalIntertwiningSeries.laurent_coeff_sum_eq a K h0 (min ρ ρ1) (lt_min hρ hρ1) (fun x hx => hs x (lt_of_lt_of_le hx (min_le_left _ _))) (P₃.natDegree + 1) (T₃.natDegree + 1)
    P₃.coeff T₃.coeff (fun i => i) (fun b => (b : ℤ) - (N + n : ℕ)) (fun x hx0 hx => by
      have hg0 : g.eval (x / r) ≠ 0 := by
        intro e
        apply hoff x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
        rw [Finset.mem_image]
        exact ⟨x / r, by rw [Multiset.mem_toFinset, mem_roots hg]; exact e, div_mul_cancel₀ _ hr0⟩
      have h3 := hrel x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
      have s1 : ∑ i ∈ Finset.range (P₃.natDegree + 1), P₃.coeff i * x ^ (i : ℤ) = P₂.eval (x / r) := by
        rw [← e3, eval_eq_sum_range]; simp
      have s2 : ∑ b ∈ Finset.range (T₃.natDegree + 1), T₃.coeff b * x ^ ((b : ℤ) - (N + n : ℕ)) = T₃.eval x * (x ^ (N + n))⁻¹ := by
        rw [eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [zpow_sub₀ hx0, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_assoc]
      have s3 : T₃.eval x = (r : ℂ) ^ n * Q₁.eval (x / r) * T.eval x := by rw [hT3, eval_mul, eval_mul, eval_comp]; simp [div_eq_inv_mul]
      rw [s1, s2, s3]
      simp only [eval_mul, eval_pow, eval_X] at h3
      generalize ((x ^ K)⁻¹ * ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν) = A at h3 ⊢
      rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hx0)]
      apply mul_left_cancel₀ hg0
      have e4 : (r : ℂ) ^ n * (x / r) ^ n = x ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hr0]
      rw [pow_add, ← e4]
      linear_combination (r : ℂ) ^ n * h3)
  refine ⟨P₃, T₃.natDegree + 1, fun x hx => ?_, fun j hj => ?_⟩
  · rw [e3]
    refine hz _ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]; exact hx
  · rw [H j]
    refine Finset.sum_eq_zero fun b hb => if_neg ?_
    have := Finset.mem_range.1 hb
    push_cast; omega

end GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
