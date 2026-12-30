import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.HenselQuadratics

open Polynomial

noncomputable def MonicQuadratic {S : Type} [CommRing S] (b c : S) : S[X] := X ^ 2 + C b * X + C c

theorem monicQuadratic_monic {S : Type} [CommRing S] (b c : S) : (MonicQuadratic b c).Monic := by
  nontriviality S
  unfold MonicQuadratic
  monicity!

theorem monicQuadratic_eval {S : Type} [CommRing S] (b c x : S) : (MonicQuadratic b c).eval x = x ^ 2 + b * x + c := by
  simp [MonicQuadratic]

theorem monicQuadratic_derivative {S : Type} [CommRing S] (b c : S) : derivative (MonicQuadratic b c) = 2 * X + C b := by
  simp only [MonicQuadratic, derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_C]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

theorem monicQuadratic_discriminant_identity {S : Type} [CommRing S] (b c : S) :
    (-4) * MonicQuadratic b c + derivative (MonicQuadratic b c) * derivative (MonicQuadratic b c) = C (b ^ 2 - 4 * c) := by
  rw [monicQuadratic_derivative, MonicQuadratic]
  simp only [map_sub, map_pow, map_mul, map_ofNat]
  ring

theorem exists_root_sq_add_self_of_henselian {R : Type} [CommRing R] (I : Ideal R) (h : HenselianRing R I) (c : R) (hc : c ∈ I) :
    ∃ y : R, y ^ 2 + y + c = 0 := by
  obtain ⟨y, hy, -⟩ := h.is_henselian (MonicQuadratic 1 c) (monicQuadratic_monic 1 c) 0 (by simpa [monicQuadratic_eval] using hc) (by simp [monicQuadratic_derivative])
  refine ⟨y, ?_⟩
  have := hy.eq_zero
  rwa [monicQuadratic_eval, one_mul] at this

variable {K : Type} [Field K]

theorem one_sub_four_mul_C_mul_X_ne_zero (p : K) : (1 : K[X]) ^ 2 - 4 * (C p * X) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp at this

theorem X_sq_sub_four_ne_zero : (X : K[X]) ^ 2 - 4 * 1 ≠ 0 := by
  have : ((X : K[X]) ^ 2 - C 4).Monic := monic_X_pow_sub_C _ two_ne_zero
  intro h
  apply this.ne_zero
  rw [← h, mul_one, map_ofNat]

theorem not_isRoot_monicQuadratic_one_C_mul_X (p : K) (hp : p ≠ 0) (x : K[X]) : ¬ (MonicQuadratic 1 (C p * X)).IsRoot x := by
  intro h
  have h0 := h.eq_zero
  rw [monicQuadratic_eval] at h0
  have h1 : x * (x + 1) = C (-p) * X := by rw [map_neg]; linear_combination h0
  have h2 : (C (-p) * X : K[X]).natDegree = 1 := natDegree_C_mul_X _ (neg_ne_zero.2 hp)
  have h3 : x * (x + 1) ≠ 0 := by
    intro h4
    rw [← h1, h4] at h2
    simp at h2
  rw [← h1, natDegree_mul (left_ne_zero_of_mul h3) (right_ne_zero_of_mul h3), natDegree_add_one] at h2
  omega

theorem not_isRoot_monicQuadratic_X_one (x : K[X]) : ¬ (MonicQuadratic X 1).IsRoot x := by
  intro h
  have h0 := h.eq_zero
  rw [monicQuadratic_eval] at h0
  have h1 : (-x) * (x + X) = 1 := by linear_combination -h0
  have h3 : (-x) * (x + X) ≠ 0 := by rw [h1]; exact one_ne_zero
  have h2 := congrArg natDegree h1
  rw [natDegree_mul (left_ne_zero_of_mul h3) (right_ne_zero_of_mul h3), natDegree_one] at h2
  have h4 := natDegree_add_le (-x) (x + X)
  rw [neg_add_cancel_left, natDegree_X] at h4
  omega

theorem monicQuadratic_evalEval (b c : K[X]) (a x : K) : (MonicQuadratic b c).evalEval a x = x ^ 2 + b.eval a * x + c.eval a := by
  simp [evalEval, monicQuadratic_eval]

theorem exists_root_or_exists_root_of_henselian {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K]
    (h : HenselianRing R (IsLocalRing.maximalIdeal R)) (π : R) (hπ : π ∈ IsLocalRing.maximalIdeal R) (a : K) :
    (∃ x, (MonicQuadratic 1 (C (algebraMap R K π) * X)).evalEval a x = 0) ∨ ∃ x, (MonicQuadratic (X : K[X]) 1).evalEval a x = 0 := by
  by_cases ha : ∃ r : R, algebraMap R K r = a
  · obtain ⟨r, rfl⟩ := ha
    obtain ⟨y, hy⟩ := exists_root_sq_add_self_of_henselian _ h (π * r) (Ideal.mul_mem_right _ _ hπ)
    refine Or.inl ⟨algebraMap R K y, ?_⟩
    have := congrArg (algebraMap R K) hy
    rw [monicQuadratic_evalEval]
    simpa using this
  · obtain ⟨s, hs⟩ : ∃ s : R, algebraMap R K s = a⁻¹ := by
      rcases ValuationRing.isInteger_or_isInteger R a with h1 | h1
      · exact absurd h1 ha
      · exact h1
    have ha0 : a ≠ 0 := fun h0 => ha ⟨0, by rw [h0, map_zero]⟩
    have hm : s ∈ IsLocalRing.maximalIdeal R := by
      by_contra hu
      obtain ⟨t, ht⟩ := (IsLocalRing.notMem_maximalIdeal.1 hu).exists_right_inv
      apply ha
      refine ⟨t, ?_⟩
      have := congrArg (algebraMap R K) ht
      rw [map_mul, map_one, hs] at this
      calc algebraMap R K t = a * (a⁻¹ * algebraMap R K t) := by rw [mul_inv_cancel_left₀ ha0]
        _ = a := by rw [this, mul_one]
    obtain ⟨y, hy⟩ := exists_root_sq_add_self_of_henselian _ h (s * s) (Ideal.mul_mem_right _ _ hm)
    refine Or.inr ⟨a * algebraMap R K y, ?_⟩
    have := congrArg (algebraMap R K) hy
    simp only [map_add, map_pow, map_mul, map_zero, hs] at this
    rw [monicQuadratic_evalEval, eval_X, eval_one]
    have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
    linear_combination a ^ 2 * this - (1 + a * a⁻¹) * h1

theorem exists_mem_maximalIdeal_ne_zero {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra R K] [IsFractionRing R K]
    (h : ¬ IsField R) : ∃ π ∈ IsLocalRing.maximalIdeal R, algebraMap R K π ≠ 0 := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq] at h
  obtain ⟨π, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨π, h1, fun h3 => h2 (IsFractionRing.injective R K (by rw [h3, map_zero]))⟩

end HilbertianFields.HilbertianProofs.HenselQuadratics
