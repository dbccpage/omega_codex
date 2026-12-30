import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.Defs

open Polynomial
noncomputable section
namespace MumfordTateTateForms.KE

theorem comp_eq_eval_map_C {O : Type} [CommRing O] (p e : O[X]) : p.comp e = (p.map C).eval e := by
  rw [eval_map]; rfl

theorem sub_X_dvd_comp_sub_self {O : Type} [CommRing O] (p e : O[X]) : e - X ∣ p.comp e - p := by
  have h := sub_dvd_eval_sub e X (p.map C)
  rwa [← comp_eq_eval_map_C, ← comp_eq_eval_map_C, comp_X] at h

theorem exists_comp_add_taylor_second_order {O : Type} [CommRing O] (Q e y : O[X]) :
    ∃ k : O[X], Q.comp (e + y) = Q.comp e + (derivative Q).comp e * y + k * y ^ 2 := by
  obtain ⟨k, hk⟩ := (Q.map C).binomExpansion e y
  refine ⟨k, ?_⟩
  rw [comp_eq_eval_map_C Q (e + y), comp_eq_eval_map_C Q e, comp_eq_eval_map_C (derivative Q) e]
  rw [derivative_map] at hk
  exact hk

theorem exists_newton_pow_dvd_comp {O : Type} [CommRing O] {Q a b : O[X]} (hab : a * Q + b * derivative Q = 1)
    (N : ℕ) : ∃ e : O[X], Q ∣ e - X ∧ Q ^ (N + 1) ∣ Q.comp e := by
  induction N with
  | zero => exact ⟨X, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨e, hX, hQ⟩ := ih
    obtain ⟨g, hg⟩ := hQ
    obtain ⟨u, hu⟩ := hX.trans (sub_X_dvd_comp_sub_self (derivative Q) e)
    obtain ⟨k, hk⟩ := exists_comp_add_taylor_second_order Q e (-(Q.comp e * b))
    refine ⟨e + -(Q.comp e * b), ?_, ?_⟩
    · have h1 : Q ∣ Q.comp e := ⟨Q ^ N * g, by rw [hg]; ring⟩
      have h2 : e + -(Q.comp e * b) - X = (e - X) - Q.comp e * b := by ring
      rw [h2]
      exact dvd_sub hX (h1.mul_right b)
    · rw [hk]
      have hu' : (derivative Q).comp e = derivative Q + Q * u := by linear_combination hu
      rw [hu', hg]
      exact ⟨g * (a - b * u) + k * b ^ 2 * Q ^ N * g ^ 2, by linear_combination (-(Q ^ (N + 1) * g)) * hab⟩

theorem exists_lift_pow_dvd_derivative {O : Type} [CommRing O] {Q a b : O[X]} (hab : a * Q + b * derivative Q = 1)
    (N : ℕ) : ∃ e : O[X], Q ∣ e - X ∧ Q ^ N ∣ derivative e := by
  obtain ⟨e, hX, hQ⟩ := exists_newton_pow_dvd_comp hab N
  refine ⟨e, hX, ?_⟩
  have h1 := pow_sub_one_dvd_derivative_of_pow_dvd hQ
  rw [Nat.add_sub_cancel, derivative_comp] at h1
  have hcop : IsCoprime Q ((derivative Q).comp e) := by
    obtain ⟨u, hu⟩ := hX.trans (sub_X_dvd_comp_sub_self (derivative Q) e)
    exact ⟨a - b * u, b, by linear_combination hab + b * hu⟩
  exact hcop.pow_left.dvd_of_dvd_mul_right h1

theorem exists_approx_eigenvector_mod_pow {O : Type} [CommRing O] {Q a b : O[X]} (hab : a * Q + b * derivative Q = 1)
    (n i : ℕ) (r : O[X]) : ∃ E : O[X], Q ^ (i + 1) ∣ Q ^ i * r - E ∧
      Q ^ n ∣ Q * derivative E - (i : O[X]) * derivative Q * E := by
  obtain ⟨e, hX, he⟩ := exists_lift_pow_dvd_derivative hab n
  obtain ⟨v, hv⟩ := hX.trans (sub_X_dvd_comp_sub_self r e)
  obtain ⟨w, hw⟩ := he
  refine ⟨Q ^ i * r.comp e, ⟨-v, by linear_combination (-(Q ^ i)) * hv⟩, ?_⟩
  refine ⟨Q ^ (i + 1) * w * (derivative r).comp e, ?_⟩
  rw [derivative_mul, derivative_comp, derivative_pow, hw, map_natCast]
  rcases i with _ | i
  · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, sub_zero]; ring
  · rw [Nat.add_sub_cancel]; push_cast; ring

theorem exists_pow_dvd_C_mul_sub_reduction {O : Type} [CommRing O] {Q : O[X]} (hc : IsCoprime Q (derivative Q))
    (n : ℕ) (c : O) (h : ∀ j < n, (2 * j + 1 : O) ∣ c) (R : O[X]) :
    ∃ S : O[X], Q ^ n ∣ C c * R - (2 * derivative S * Q - (2 * n - 1) * S * derivative Q) := by
  obtain ⟨a, b, hab⟩ := hc
  suffices H : ∀ k ≤ n, ∀ R : O[X], ∃ S : O[X],
      Q ^ n ∣ C c * (Q ^ (n - k) * R) - (2 * derivative S * Q - (2 * n - 1) * S * derivative Q) by
    obtain ⟨S, hS⟩ := H n le_rfl R
    exact ⟨S, by simpa using hS⟩
  intro k
  induction k with
  | zero =>
    intro _ R
    refine ⟨0, ⟨C c * R, ?_⟩⟩
    rw [Nat.sub_zero]
    simp only [derivative_zero, mul_zero, zero_mul, sub_zero]
    ring
  | succ k ih =>
    intro hk R
    obtain ⟨j, rfl⟩ : ∃ j, n = j + k + 1 := ⟨n - (k + 1), by omega⟩
    obtain ⟨E, hE1, hE2⟩ := exists_approx_eigenvector_mod_pow hab (j + k + 1) j (b * R)
    have hR2 : Q ^ (j + 1) ∣ Q ^ j * R - derivative Q * E := by
      have e3 : Q ^ j * R - derivative Q * E =
          Q ^ j * R * (a * Q) + derivative Q * (Q ^ j * (b * R) - E) := by
        linear_combination (-(Q ^ j * R)) * hab
      rw [e3]
      exact dvd_add ⟨R * a, by ring⟩ (dvd_mul_of_dvd_right hE1 _)
    obtain ⟨R₂, hR₂⟩ := hR2
    obtain ⟨S₂, hS₂⟩ := ih (by omega) R₂
    obtain ⟨c₁, hc₁⟩ := h k (by omega)
    have e1 : j + k + 1 - (k + 1) = j := by omega
    have e2 : j + k + 1 - k = j + 1 := by omega
    rw [e2] at hS₂
    rw [e1]
    obtain ⟨u, hu⟩ := hS₂
    obtain ⟨v, hv⟩ := hE2
    have hCc : C c = (2 * (k : O[X]) + 1) * C c₁ := by
      rw [hc₁]; simp only [map_mul, map_add, map_one, map_natCast, map_ofNat]
    refine ⟨S₂ - C c₁ * E, ⟨u + 2 * C c₁ * v, ?_⟩⟩
    rw [derivative_sub, derivative_C_mul]
    push_cast at hu ⊢
    linear_combination (C c) * hR₂ + hu + 2 * C c₁ * hv + (derivative Q * E) * hCc

theorem natDegree_cubic_reduction_operator_le {O : Type} [CommRing O] {Q : O[X]} (hd : Q.natDegree = 3) (n d : ℕ) (S : O[X])
    (hS : S.natDegree ≤ d + 1) :
    (2 * derivative S * Q - (2 * n - 1) * S * derivative Q).natDegree ≤ d + 3 := by
  have e1 : (2 * derivative S * Q - (2 * (n : O[X]) - 1) * S * derivative Q) =
      C 2 * (derivative S * Q) - C (2 * (n : O) - 1) * (S * derivative Q) := by
    simp only [map_sub, map_mul, map_ofNat, map_natCast, map_one]; ring
  rw [e1]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := natDegree_derivative_le S
    omega
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := natDegree_derivative_le Q
    omega

theorem red_zero {O : Type} [CommRing O] {Q : O[X]} (hm : Q.Monic) (hd : Q.natDegree = 3) (hc : IsCoprime Q (derivative Q))
    (n m : ℕ) (c : O) (h : ∀ j < n, (2 * j + 1 : O) ∣ c) (R : O[X]) (hR : R.natDegree ≤ 3 * n + (m + 1)) :
    ∃ S R₁ : O[X], S.natDegree ≤ 3 * n ∧ R₁.natDegree ≤ m + 1 ∧
      C c * R = R₁ * Q ^ n + 2 * derivative S * Q - (2 * n - 1) * S * derivative Q := by
  rcases n with _ | n'
  · refine ⟨0, C c * R, by simp, ?_, by simp⟩
    refine (natDegree_C_mul_le _ _).trans ?_
    omega
  obtain ⟨S₀, hS₀⟩ := exists_pow_dvd_C_mul_sub_reduction hc (n' + 1) c h R
  have hmn : (Q ^ (n' + 1)).Monic := hm.pow _
  have hdegn : (Q ^ (n' + 1)).natDegree = 3 * (n' + 1) := by rw [hm.natDegree_pow, hd]; ring
  have hne1 : Q ^ (n' + 1) ≠ 1 := by
    intro h1
    have := congrArg natDegree h1
    rw [hdegn, natDegree_one] at this
    omega
  have hSlt := natDegree_modByMonic_lt S₀ hmn hne1
  have hdiv := modByMonic_add_div S₀ (Q ^ (n' + 1))
  generalize S₀ %ₘ Q ^ (n' + 1) = S at hdiv hSlt
  generalize S₀ /ₘ Q ^ (n' + 1) = H at hdiv
  subst hdiv
  rw [hdegn] at hSlt
  have hT : Q ^ (n' + 1) ∣ C c * R -
      (2 * derivative S * Q - (2 * ((n' + 1 : ℕ) : O[X]) - 1) * S * derivative Q) := by
    obtain ⟨w, hw⟩ := hS₀
    refine ⟨w + (2 * derivative H * Q + H * derivative Q), ?_⟩
    rw [derivative_add, derivative_mul, derivative_pow_succ] at hw
    simp only [map_add, map_natCast, map_one] at hw
    push_cast at hw ⊢
    linear_combination hw
  obtain ⟨R₁, hR₁⟩ := hT
  refine ⟨S, R₁, by omega, ?_, by linear_combination hR₁⟩
  have hTdeg : (C c * R - (2 * derivative S * Q - (2 * ((n' + 1 : ℕ) : O[X]) - 1) * S * derivative Q)).natDegree
      ≤ 3 * (n' + 1) + (m + 1) :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hR)
      ((natDegree_cubic_reduction_operator_le hd (n' + 1) (3 * n' + 1) S (by omega)).trans (by omega)))
  have e4 : R₁ = (Q ^ (n' + 1) * R₁) /ₘ Q ^ (n' + 1) := (mul_divByMonic_cancel_left R₁ hmn).symm
  rw [e4, natDegree_divByMonic _ hmn, ← hR₁, hdegn]
  omega

theorem eq_zero_of_linear_add_cubic_reduction_eq_zero {F : Type} [Field F] [CharZero F] {Q : F[X]} (hm : Q.Monic) (hd : Q.natDegree = 3)
    (t₀ t₁ : F) (S : F[X])
    (h : (C t₀ + C t₁ * X) + derivative S * Q + C (1 / 2 : F) * (S * derivative Q) = 0) : S = 0 := by
  by_contra hS
  obtain ⟨d, hdS⟩ : ∃ d, S.natDegree = d := ⟨_, rfl⟩
  have hlc : S.coeff d ≠ 0 := by rw [← hdS]; exact leadingCoeff_ne_zero.mpr hS
  have hQ3 : Q.coeff 3 = 1 := by rw [← hd]; exact hm
  have hQ'2 : (derivative Q).natDegree ≤ 2 := (natDegree_derivative_le Q).trans (by omega)
  have hc1 : (C t₀ + C t₁ * X).coeff (d + 2) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have : (C t₀ + C t₁ * X).natDegree ≤ 1 := by compute_degree
    omega
  have hc3 : (S * derivative Q).coeff (d + 2) = S.coeff d * 3 := by
    rw [coeff_mul_add_eq_of_natDegree_le hdS.le hQ'2, coeff_derivative, hQ3]; norm_num
  have hc2 : (derivative S * Q).coeff (d + 2) = S.coeff d * d := by
    rcases d with _ | d'
    · rw [derivative_of_natDegree_zero hdS]; simp
    · have e5 : d' + 1 + 2 = d' + 3 := by omega
      have hS' : (derivative S).natDegree ≤ d' := (natDegree_derivative_le S).trans (by omega)
      rw [e5, coeff_mul_add_eq_of_natDegree_le hS' hd.le, coeff_derivative, hQ3]
      push_cast; ring
  have key := congrArg (fun p => p.coeff (d + 2)) h
  simp only [coeff_add, coeff_C_mul, coeff_zero, hc1, hc2, hc3] at key
  have h6 : S.coeff d * ((2 * d + 3 : ℕ) : F) = 0 := by push_cast; linear_combination 2 * key
  rcases mul_eq_zero.mp h6 with h7 | h7
  · exact hlc h7
  · exact (Nat.cast_ne_zero.mpr (by omega)) h7

theorem red_uniq {F : Type} [Field F] [CharZero F] {Q : F[X]} (hm : Q.Monic) (hd : Q.natDegree = 3)
    (hc : IsCoprime Q (derivative Q)) (n : ℕ) (t₀ t₁ : F) (S : F[X])
    (h : (C t₀ + C t₁ * X) * Q ^ n + derivative S * Q - C ((n : F) - 1 / 2) * S * derivative Q = 0) :
    t₀ = 0 ∧ t₁ = 0 ∧ S = 0 := by
  induction n generalizing S with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_sub, C_neg] at h
    have h0 : (C t₀ + C t₁ * X) + derivative S * Q + C (1 / 2 : F) * (S * derivative Q) = 0 := by
      linear_combination h
    have hS := eq_zero_of_linear_add_cubic_reduction_eq_zero hm hd t₀ t₁ S h0
    subst hS
    have h1 : C t₀ + C t₁ * X = 0 := by simpa using h0
    have e0 := congrArg (fun p => p.coeff 0) h1
    have e1 := congrArg (fun p => p.coeff 1) h1
    simp at e0 e1
    exact ⟨e0, e1, rfl⟩
  | succ n ih =>
    have hk : (((n + 1 : ℕ) : F) - 1 / 2) ≠ 0 := by
      intro h0
      have h2 : ((2 * n + 1 : ℕ) : F) = 0 := by push_cast at h0 ⊢; linear_combination 2 * h0
      exact (Nat.cast_ne_zero.mpr (by omega)) h2
    have h1 : C (((n + 1 : ℕ) : F) - 1 / 2) * S * derivative Q =
        Q * ((C t₀ + C t₁ * X) * Q ^ n + derivative S) := by
      linear_combination -h
    have hQS : Q ∣ S := by
      have h2 := hc.dvd_of_dvd_mul_right (⟨_, h1⟩ : Q ∣ C (((n + 1 : ℕ) : F) - 1 / 2) * S * derivative Q)
      have h3 : S = C ((((n + 1 : ℕ) : F) - 1 / 2)⁻¹) * (C (((n + 1 : ℕ) : F) - 1 / 2) * S) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hk, C_1, one_mul]
      rw [h3]
      exact dvd_mul_of_dvd_right h2 _
    obtain ⟨S₁, rfl⟩ := hQS
    have hCk : C (((n + 1 : ℕ) : F) - 1 / 2) = C ((n : F) - 1 / 2) + 1 := by
      rw [← C_1, ← C_add]; congr 1; push_cast; ring
    have h4 : Q * ((C t₀ + C t₁ * X) * Q ^ n + derivative S₁ * Q - C ((n : F) - 1 / 2) * S₁ * derivative Q) = 0 := by
      rw [hCk, derivative_mul] at h
      linear_combination h
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 hm.ne_zero
    · obtain ⟨a0, a1, a2⟩ := ih S₁ h5
      exact ⟨a0, a1, by rw [a2, mul_zero]⟩

theorem weierstrassCubic_monic_natDegree_derivative {O : Type} [CommRing O] [Nontrivial O] (a b : ℤ) : (cq a b (X : O[X])).Monic ∧
    (cq a b (X : O[X])).natDegree = 3 ∧ derivative (cq a b (X : O[X])) = cq' a X ∧ (psi a b (X : O[X])).Monic := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cq; monicity!
  · unfold cq; compute_degree!
  · unfold cq cq'
    rw [← C_eq_intCast, ← C_eq_intCast]
    simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_C, map_natCast]
    norm_num
  · unfold psi; monicity!
theorem cubic_derivative_bezout_discriminant {O : Type} [CommRing O] (a b : ℤ) (x : O) :
    (27 * b - 18 * a * x) * cq a b x + (6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2) * cq' a x = 4 * a ^ 3 + 27 * b ^ 2 := by
  unfold cq cq'; ring

end MumfordTateTateForms.KE
