import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue

open Polynomial Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiouvillePolynomialDivisibility
open GeneralLinearForms.SphericalVectors

theorem rev_eval (p : ℂ[X]) {T : ℂ} (hT : T ≠ 0) : p.reverse.eval T = T ^ p.natDegree * p.eval T⁻¹ := by
  haveI : Invertible (T⁻¹) := invertibleOfNonzero (inv_ne_zero hT)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) (T⁻¹) p
  have e : ⅟(T⁻¹) = T := by rw [invOf_eq_inv, inv_inv]
  rw [e] at h
  simp only [eval₂_id] at h
  rw [← h, inv_pow]
  field_simp

theorem poly_eq {p r : ℂ[X]} (h : ∀ T : ℂ, T ≠ 0 → p.eval T = r.eval T) : p = r := by
  refine eq_of_infinite_eval_eq p r (Set.Infinite.mono (s := {T : ℂ | T ≠ 0}) (fun T hT => h T hT) ?_)
  exact (Set.finite_singleton (0 : ℂ)).infinite_compl

theorem dvd (R R' P P' : ℂ[X]) (hP : P.eval 0 = 1) (hP' : P'.eval 0 = 1) (r : ∀ z ∈ P.roots, 1 < ‖z‖) (r' : ∀ z ∈ P'.roots, 1 < ‖z‖)
    (h : ∀ T : ℂ, T ≠ 0 → R.eval T * P'.eval T⁻¹ = R'.eval T⁻¹ * P.eval T) : P ∣ R := by
  have P0 : P ≠ 0 := fun e => by simp [e] at hP
  have P0' : P' ≠ 0 := fun e => by simp [e] at hP'
  have key : R * (P'.reverse * X ^ R'.natDegree) = P * (R'.reverse * X ^ P'.natDegree) := by
    refine poly_eq fun T hT => ?_
    simp only [eval_mul, eval_pow, eval_X, rev_eval _ hT]
    linear_combination (T ^ P'.natDegree * T ^ R'.natDegree) * h T hT
  have cop : IsCoprime P (P'.reverse * X ^ R'.natDegree) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ _ _).2 fun a => ?_
    simp only [coe_aeval_eq_eval]
    by_cases ha : P.eval a = 0
    · right
      have h1 : 1 < ‖a‖ := r a ((mem_roots P0).2 ha)
      have a0 : a ≠ 0 := fun e => by rw [e, norm_zero] at h1; linarith
      rw [eval_mul, eval_pow, eval_X, rev_eval _ a0]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ a0) fun e => ?_) (pow_ne_zero _ a0)
      have h2 := r' a⁻¹ ((mem_roots P0').2 e)
      rw [norm_inv] at h2
      have : ‖a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    · exact Or.inl ha
  exact cop.dvd_of_dvd_mul_right (key ▸ dvd_mul_right _ _)

theorem main : LiouvilleTypeTheorem := by
  intro R R' P P' K₀ hR hR' hP hP' r r' h
  have P0 : P ≠ 0 := fun e => by simp [e] at hP
  have P0' : P' ≠ 0 := fun e => by simp [e] at hP'
  obtain ⟨H, rfl⟩ := dvd R R' P P' hP hP' r r' h
  obtain ⟨H', rfl⟩ := dvd R' (P * H) P' P hP' hP r' r fun T hT => by
    have := h T⁻¹ (inv_ne_zero hT)
    rw [inv_inv] at this
    exact this.symm
  have key : (P * P'.reverse) * (H * X ^ H'.natDegree) = (P * P'.reverse) * H'.reverse := by
    refine poly_eq fun T hT => ?_
    have := h T hT
    simp only [eval_mul, eval_pow, eval_X, rev_eval _ hT] at this ⊢
    linear_combination (T ^ P'.natDegree * T ^ H'.natDegree) * this
  have hH : H * X ^ H'.natDegree = H'.reverse := mul_left_cancel₀ (mul_ne_zero P0 (by simpa using P0')) key
  have hd : H.natDegree = 0 := by
    by_cases H0 : H = 0
    · simp [H0]
    · have h1 := reverse_natDegree_le H'
      rw [← hH, natDegree_mul_X_pow _ H0] at h1
      omega
  have hC := eq_C_of_natDegree_eq_zero hd
  have h0 : H.coeff 0 = K₀ := by
    rw [eval_mul, hP, one_mul] at hR
    rw [← hR, coeff_zero_eq_eval_zero]
  rw [hC, h0, mul_comm]

end GeneralLinearForms.Proofs₂.LiouvillePolynomialDivisibility
