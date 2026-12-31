import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open Polynomial

namespace NewtonApproximation
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem aevalAeval_eq_eval_map_aeval₂ (s x : A) (p : K[X][X]) : aevalAeval s x p = (p.map (aeval s : K[X] →ₐ[K] A).toRingHom).eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp

theorem map_aevalAeval_algHom (φ : A →ₐ[K] B) (s x : A) (p : K[X][X]) : φ (aevalAeval s x p) = aevalAeval (φ s) (φ x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [aeval_algHom_apply]

theorem aevalAeval_zero_left (x : A) (p : K[X][X]) : aevalAeval 0 x p = aeval x (p.map (evalRingHom 0)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n a =>
    have : aeval (0 : A) a = algebraMap K A (eval 0 a) := by
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
    rw [← C_mul_X_pow_eq_monomial]
    simp [this]

theorem dvd_aevalAeval_sub {t s s' x x' : A} (hs : t ∣ s - s') (hx : t ∣ x - x') (p : K[X][X]) : t ∣ aevalAeval s x p - aevalAeval s' x' p := by
  have q : ∀ a b : A, t ∣ a - b ↔ Ideal.Quotient.mkₐ K (Ideal.span {t}) a = Ideal.Quotient.mkₐ K (Ideal.span {t}) b := fun a b => by
    rw [← Ideal.mem_span_singleton]
    exact Ideal.Quotient.eq.symm
  rw [q, map_aevalAeval_algHom, map_aevalAeval_algHom, (q _ _).1 hs, (q _ _).1 hx]

theorem aevalAeval_add_taylor (s x y : A) (p : K[X][X]) :
    ∃ k, aevalAeval s (x + y) p = aevalAeval s x p + aevalAeval s x (derivative p) * y + k * y ^ 2 := by
  obtain ⟨k, hk⟩ := (p.map (aeval s : K[X] →ₐ[K] A).toRingHom).binomExpansion x y
  exact ⟨k, by rw [aevalAeval_eq_eval_map_aeval₂, aevalAeval_eq_eval_map_aeval₂, aevalAeval_eq_eval_map_aeval₂, hk, derivative_map]⟩

theorem derivative_unit_mod_of_separable_key {h : K[X][X]} (hs : (h.map (evalRingHom 0)).Separable) {t s x : A} (h1 : t ∣ s) (h2 : aevalAeval s x h = 0) :
    ∃ u, t ∣ 1 - u * aevalAeval s x (derivative h) := by
  obtain ⟨a, b, e⟩ := hs
  have e' := congrArg (aeval x) e
  rw [map_add, map_mul, map_mul, map_one, derivative_map, ← aevalAeval_zero_left, ← aevalAeval_zero_left] at e'
  have z : t ∣ x - x := by simp
  have c1 := dvd_aevalAeval_sub (s' := 0) (by simpa using h1) z h
  have c2 := dvd_aevalAeval_sub (s' := 0) (by simpa using h1) z (derivative h)
  rw [h2, zero_sub, dvd_neg] at c1
  refine ⟨aeval x b, ?_⟩
  have : 1 - aeval x b * aevalAeval s x (derivative h) = aeval x a * aevalAeval 0 x h -
      aeval x b * (aevalAeval s x (derivative h) - aevalAeval 0 x (derivative h)) := by
    rw [← e']
    ring
  rw [this]
  exact dvd_sub (c1.mul_left _) (c2.mul_left _)

theorem exists_newton_polynomial_approximation {h : K[X][X]} (hs : (h.map (evalRingHom 0)).Separable) {t s₀ x₀ : A} (h1 : t ∣ s₀) (h2 : aevalAeval s₀ x₀ h = 0) (n : ℕ) :
    ∃ Y : A[X], ∀ c : A, t ∣ Y.eval c - x₀ ∧ t ^ (n + 1) ∣ aevalAeval (c * t) (Y.eval c) h := by
  have d : ∀ c : A, t ∣ c * t - s₀ := fun c => dvd_sub (dvd_mul_left t c) h1
  induction n with
  | zero =>
    refine ⟨C x₀, fun c => ⟨by simp, ?_⟩⟩
    have := dvd_aevalAeval_sub (d c) (by simp : t ∣ x₀ - x₀) h
    rw [h2, sub_zero] at this
    rwa [zero_add, pow_one, eval_C]
  | succ n ih =>
    obtain ⟨Y, hY⟩ := ih
    obtain ⟨u, hu⟩ := derivative_unit_mod_of_separable_key hs h1 h2
    refine ⟨Y - C u * aevalAeval (X * C t) Y h, fun c => ?_⟩
    obtain ⟨y1, y2⟩ := hY c
    have g : (aevalAeval (X * C t) Y h).eval c = aevalAeval (c * t) (Y.eval c) h := by
      have := map_aevalAeval_algHom ((aeval c : A[X] →ₐ[A] A).restrictScalars K) (X * C t) Y h
      simpa [mul_comm c t] using this
    rw [eval_sub, eval_mul, eval_C, g]
    set H := aevalAeval (c * t) (Y.eval c) h with hH
    have tH : t ∣ H := (dvd_pow_self t n.succ_ne_zero).trans y2
    constructor
    · rw [sub_right_comm]
      exact dvd_sub y1 (tH.mul_left u)
    · obtain ⟨k, hk⟩ := aevalAeval_add_taylor (c * t) (Y.eval c) (-(u * H)) h
      have c2 := dvd_aevalAeval_sub (d c) y1 (derivative h)
      have e : aevalAeval (c * t) (Y.eval c - u * H) h = H * ((1 - u * aevalAeval s₀ x₀ (derivative h)) -
          u * (aevalAeval (c * t) (Y.eval c) (derivative h) - aevalAeval s₀ x₀ (derivative h)) + k * u ^ 2 * H) := by
        rw [sub_eq_add_neg, hk, ← hH]
        ring
      rw [e, pow_succ]
      exact mul_dvd_mul y2 (dvd_add (dvd_sub hu (c2.mul_left u)) (tH.mul_left _))
end NewtonApproximation
open NewtonApproximation

theorem newton_polynomial_approximation : HilbertianFields.NewtonPolynomialApproximation := by
  intro K O _ _ _ _ t β N h ht hs
  by_cases ex : ∃ (c : K) (ξ : O), aevalAeval (c • t) ξ h = 0 ∧ ¬ IsUnit (ξ - β)
  swap
  · exact ⟨0, fun c ξ a b => absurd ⟨c, ξ, a, b⟩ ex⟩
  obtain ⟨c₀, ξ₀, r₀, b₀⟩ := ex
  have sm : ∀ c : K, t ∣ c • t := fun c => by
    rw [Algebra.smul_def]
    exact dvd_mul_left _ _
  obtain ⟨Y, hY⟩ := exists_newton_polynomial_approximation hs (sm c₀) r₀ N
  refine ⟨Y, fun c ξ r b => ?_⟩
  obtain ⟨y1, y2⟩ := hY (algebraMap K O c)
  rw [← Algebra.smul_def] at y2
  set y := Y.eval (algebraMap K O c)
  have mt : ∀ z : O, t ∣ z → z ∈ IsLocalRing.maximalIdeal O := by
    rintro z ⟨a, rfl⟩
    exact Ideal.mul_mem_right _ _ ht
  have m1 : y - ξ ∈ IsLocalRing.maximalIdeal O := by
    have : y - ξ = (y - ξ₀) + (ξ₀ - β) - (ξ - β) := by ring
    rw [this]
    exact sub_mem (add_mem (mt _ y1) b₀) b
  obtain ⟨u, hu⟩ := derivative_unit_mod_of_separable_key hs (sm c) r
  obtain ⟨k, hk⟩ := aevalAeval_add_taylor (c • t) ξ (y - ξ) h
  rw [add_sub_cancel, r, zero_add] at hk
  have un : IsUnit (aevalAeval (c • t) ξ (derivative h) + k * (y - ξ)) := by
    by_contra hn
    have h1 : aevalAeval (c • t) ξ (derivative h) ∈ IsLocalRing.maximalIdeal O := by
      have := sub_mem (show _ ∈ IsLocalRing.maximalIdeal O from hn) (Ideal.mul_mem_left _ k m1)
      rwa [add_sub_cancel_right] at this
    have h2 := add_mem (mt _ hu) (Ideal.mul_mem_left _ u h1)
    rw [sub_add_cancel] at h2
    exact h2 isUnit_one
  have e : aevalAeval (c • t) y h = (y - ξ) * (aevalAeval (c • t) ξ (derivative h) + k * (y - ξ)) := by
    rw [hk]
    ring
  rw [e, un.dvd_mul_right] at y2
  rw [← neg_sub, dvd_neg]
  exact (pow_dvd_pow t N.le_succ).trans y2

end HilbertianFields.HilbertianProofs
