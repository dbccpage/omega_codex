import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Completion.Statement
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace NonPolarizableAndCovers
open MvPolynomial

theorem completion_lemma17 (g : Polynomial ℂ) (N : ℕ) (K ρ : ℝ) (hρ : 0 < ρ)
    (hg : ∀ t : ℂ, ‖t‖ < ρ → ‖g.eval t‖ ≤ K * ‖t‖ ^ N) : ∀ k < N, g.coeff k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hdvd : (Polynomial.X ^ k : Polynomial ℂ) ∣ g :=
      Polynomial.X_pow_dvd_iff.mpr (fun j hj => ih j hj (lt_trans hj hk))
    obtain ⟨r, hr⟩ := hdvd
    have hcoeff : g.coeff k = r.eval 0 := by
      rw [hr, mul_comm, ← Polynomial.coeff_zero_eq_eval_zero]
      simpa using Polynomial.coeff_mul_X_pow r k 0
    rw [hcoeff]
    have hbd : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, ‖r.eval t‖ ≤ K * ‖t‖ ^ (N - k) := by
      have hball : ∀ᶠ t in nhds (0 : ℂ), ‖t‖ < ρ := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with t ht
        simpa using ht
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hball] with t ht htne
      have ht0 : t ≠ 0 := htne
      have hpos : 0 < ‖t‖ ^ k := pow_pos (norm_pos_iff.mpr ht0) k
      have h1 := hg t ht
      rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow] at h1
      have hsplit : ‖t‖ ^ N = ‖t‖ ^ k * ‖t‖ ^ (N - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk.le]
      rw [hsplit] at h1
      have h2 : ‖t‖ ^ k * ‖r.eval t‖ ≤ ‖t‖ ^ k * (K * ‖t‖ ^ (N - k)) := by
        calc ‖t‖ ^ k * ‖r.eval t‖ ≤ K * (‖t‖ ^ k * ‖t‖ ^ (N - k)) := h1
          _ = ‖t‖ ^ k * (K * ‖t‖ ^ (N - k)) := by ring
      exact le_of_mul_le_mul_left h2 hpos
    have hlim1 : Filter.Tendsto (fun t => ‖r.eval t‖) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds ‖r.eval 0‖) :=
      ((r.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).norm
    have hlim2 : Filter.Tendsto (fun t : ℂ => K * ‖t‖ ^ (N - k)) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℂ => K * ‖t‖ ^ (N - k)) := by fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
      simp only [norm_zero, zero_pow (show N - k ≠ 0 by omega), mul_zero] at h0
      exact h0
    have hle : ‖r.eval 0‖ ≤ 0 := le_of_tendsto_of_tendsto hlim1 hlim2 hbd
    exact norm_le_zero_iff.mp hle

def CompletionDef1 {n : ℕ} (v : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) : Polynomial ℂ :=
  aeval (fun i => Polynomial.C (v i) * Polynomial.X) Q

theorem completion_lemma16 {n : ℕ} (v : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) (t : ℂ) :
    (CompletionDef1 v Q).eval t = eval (t • v) Q := by
  unfold CompletionDef1
  induction Q using MvPolynomial.induction_on <;> simp_all <;> left <;> ring

theorem completion_lemma19 {n : ℕ} (d : Fin n →₀ ℕ) : Finsupp.degree d = ∑ i ∈ d.support, d i := by
  rfl

theorem completion_lemma15 {n : ℕ} (v : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    (CompletionDef1 v Q).coeff k = eval v (homogeneousComponent k Q) := by
  unfold CompletionDef1
  refine MvPolynomial.induction_on' Q ?_ ?_
  · intro u a
    have hprod : (u.prod fun i e => (Polynomial.C (v i) * Polynomial.X) ^ e)
        = Polynomial.C (u.prod fun i e => v i ^ e) * Polynomial.X ^ (Finsupp.degree u) := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod,
        map_pow, completion_lemma19 u]
    rw [aeval_monomial, hprod, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [homogeneousComponent_apply, support_monomial, if_neg ha, Finset.filter_singleton]
      by_cases hk : Finsupp.degree u = k
      · rw [if_pos hk.symm, if_pos hk, Finset.sum_singleton, coeff_monomial, if_pos rfl, eval_monomial]
      · rw [if_neg (Ne.symm hk), if_neg hk, Finset.sum_empty, map_zero]
  · intro p q hp hq
    simp only [map_add, Polynomial.coeff_add, hp, hq]

theorem completion_lemma20 {n : ℕ} (x y : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    eval y (bind₁ (fun i => X i + C (x i)) P) = eval (y + x) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem completion_lemma23 {n : ℕ} (x : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    bind₁ (fun i => X i - C (x i)) (bind₁ (fun i => X i + C (x i)) P) = P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem completion_lemma18 {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (N : ℕ) (K r : ℝ) (hr : 0 < r)
    (hQ : ∀ y ∈ Metric.ball (0 : Fin n → ℂ) r, ‖eval y Q‖ ≤ K * ‖y‖ ^ N) :
    ∀ d : Fin n →₀ ℕ, Finsupp.degree d < N → coeff d Q = 0 := by
  have hcomp : ∀ k < N, homogeneousComponent k Q = 0 := by
    intro k hk
    apply MvPolynomial.funext
    intro v
    rw [map_zero, ← completion_lemma15]
    have hv : 0 ≤ ‖v‖ := norm_nonneg v
    refine completion_lemma17 (CompletionDef1 v Q) N (K * ‖v‖ ^ N) (r / (‖v‖ + 1))
      (div_pos hr (by positivity)) ?_ k hk
    intro t ht
    rw [completion_lemma16]
    have hnorm : ‖t • v‖ = ‖t‖ * ‖v‖ := norm_smul t v
    have hin : t • v ∈ Metric.ball (0 : Fin n → ℂ) r := by
      rw [mem_ball_zero_iff, hnorm]
      have h1 : ‖t‖ * (‖v‖ + 1) < r := by rwa [lt_div_iff₀ (by positivity)] at ht
      nlinarith [norm_nonneg t]
    calc ‖eval (t • v) Q‖ ≤ K * ‖t • v‖ ^ N := hQ _ hin
      _ = K * ‖v‖ ^ N * ‖t‖ ^ N := by rw [hnorm, mul_pow]; ring
  intro d hd
  have h := congrArg (coeff d) (hcomp _ hd)
  rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, if_pos rfl, CompatibilityTheory.MvPolynomial.coeff_zero] at h
  exact h

theorem completion_lemma21 {n : ℕ} (x : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) (N : ℕ)
    (hQ : ∀ d : Fin n →₀ ℕ, Finsupp.degree d < N → coeff d Q = 0) :
    bind₁ (fun i => X i - C (x i)) Q ∈ (RingHom.ker (eval x)) ^ N := by
  rw [Q.as_sum, map_sum]
  refine Ideal.sum_mem _ (fun d hd => ?_)
  have hdeg : N ≤ Finsupp.degree d := by
    by_contra h
    exact (CompatibilityTheory.MvPolynomial.mem_support_iff.mp hd) (hQ d (not_le.mp h))
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ ?_
  refine Ideal.pow_le_pow_right hdeg ?_
  rw [completion_lemma19 d, ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow ?_ _)
  rw [RingHom.mem_ker]
  simp

theorem completion_lemma22 : VanishingOrderMemIdealPow := by
  intro n P x N K r hr hP
  have hcoeff := completion_lemma18 (bind₁ (fun i => X i + C (x i)) P) N K r hr (by
    intro y hy
    rw [completion_lemma20]
    have hy' : y + x ∈ Metric.ball x r := by
      rw [mem_ball_zero_iff] at hy
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact hy
    simpa [add_sub_cancel_right] using hP (y + x) hy')
  rw [← completion_lemma23 x P]
  exact completion_lemma21 x _ N hcoeff

end NonPolarizableAndCovers

end
