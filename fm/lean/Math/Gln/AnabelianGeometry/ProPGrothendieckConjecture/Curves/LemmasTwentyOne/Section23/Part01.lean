import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial ProPGrothendieck.CurveTowers.U.V
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K F : Type} [NormedField K] [IsUltrametricDist K] [Field F] [Algebra K F] {v : AbsoluteValue F ℝ} {x : F}
theorem fs_ad {a b : K} {r : ℝ} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a + b‖ ≤ r := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
omit [IsUltrametricDist K] in
theorem fs_mu {a b : K} {r : ℝ} (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ r) : ‖a * b‖ ≤ r := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans k
theorem norm_coeff_mul_pow_le_abs_aeval [IsAlgClosed K] (vc : ∀ c : K, v (algebraMap _ F c) = ‖c‖) (ga : ∀ c : K, v (x - algebraMap _ F c) = max (v x) ‖c‖) (P : K[X]) : ∀ i, ‖P.coeff i‖ * v x ^ i ≤ v (aeval x P) := by
  induction h : P.natDegree generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h, aeval_C, vc]
    rintro (_ | i) <;> simp [coeff_C]
  | succ n ih =>
    obtain ⟨a, e⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 e
    have q0 : Q ≠ 0 := by rintro rfl; simp at h
    rw [natDegree_mul (X_sub_C_ne_zero a) q0, natDegree_X_sub_C] at h
    have k := ih Q (by omega)
    have k2 : ∀ i, ‖a * Q.coeff i‖ * v x ^ i ≤ max (v x) ‖a‖ * v (aeval x Q) := fun i => by
      rw [norm_mul, mul_assoc]; exact mul_le_mul (le_max_right _ _) (k i) (by positivity) (by positivity)
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, ga, sub_mul]
    rintro (_ | i)
    · simpa using k2 0
    rw [coeff_sub, coeff_X_mul, coeff_C_mul, sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)).trans ?_
    rw [max_mul_of_nonneg _ _ (by positivity), norm_neg]
    refine max_le ?_ (k2 _)
    rw [pow_succ', mul_left_comm]
    exact mul_le_mul (le_max_left _ _) (k i) (by positivity) (by positivity)
theorem cubic_coeff_mul_pow_le_of_abs_le [IsAlgClosed K] (vc : ∀ c : K, v (algebraMap _ F c) = ‖c‖) (ga : ∀ c : K, v (x - algebraMap _ F c) = max (v x) ‖c‖) (a b c d : K) {z : F} {r : ℝ}
    (e : z = algebraMap _ F a * x ^ 3 + algebraMap _ F b * x ^ 2 + algebraMap _ F c * x + algebraMap _ F d) (h : v z ≤ r) : ‖a‖ * v x ^ 3 ≤ r ∧ ‖b‖ * v x ^ 2 ≤ r ∧ ‖c‖ * v x ≤ r ∧ ‖d‖ ≤ r := by
  have k := fun i => (norm_coeff_mul_pow_le_abs_aeval vc ga (Cubic.toPoly ⟨a, b, c, d⟩) i).trans (le_of_eq_of_le (congrArg v (show _ = z by simp [e, Cubic.toPoly])) h)
  exact ⟨by simpa using k 3, by simpa using k 2, by simpa using k 1, by simpa using k 0⟩
theorem fs_end {ξ η δ b c d : K} {ε : ℝ} (t : ‖(2 : K)‖ = 1) (x0 : ξ ≠ 0) (d0 : δ ≠ 0) (h : η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ + d) (e1 : ε < 1) (h1 : ‖η - δ * ξ ^ 2‖ ≤ ε * (‖δ‖ * ‖ξ‖ ^ 2))
    (h2 : ‖c + 2 * b * ξ‖ ≤ ε * ‖ξ‖ ^ 2) (h3 : ‖2 * d + c * ξ‖ ≤ ε * ‖ξ‖ ^ 3) : ‖ξ * δ ^ 2 - 1‖ ≤ ε ∧ ‖η * δ ^ 3 - 1‖ ≤ ε := by
  have t0 : (2 : K) ≠ 0 := fun o => by simp [o] at t
  have n0 := norm_pos_iff.2 x0
  have n1 := norm_pos_iff.2 d0
  obtain ⟨e, rfl⟩ : ∃ e, η = δ * ξ ^ 2 * (1 + e) := ⟨η / (δ * ξ ^ 2) - 1, by field⟩
  obtain ⟨A, a⟩ : ∃ A, c + 2 * b * ξ = A * (2 * ξ ^ 2) := ⟨_, (div_mul_cancel₀ _ (mul_ne_zero t0 (pow_ne_zero _ x0))).symm⟩
  obtain ⟨B, a'⟩ : ∃ B, 2 * d + c * ξ = B * (2 * ξ ^ 3) := ⟨_, (div_mul_cancel₀ _ (mul_ne_zero t0 (pow_ne_zero _ x0))).symm⟩
  rw [show δ * ξ ^ 2 * (1 + e) - δ * ξ ^ 2 = e * (δ * ξ ^ 2) by ring, norm_mul, norm_mul, norm_pow] at h1
  rw [a, norm_mul, norm_mul, norm_pow, t, one_mul] at h2
  rw [a', norm_mul, norm_mul, norm_pow, t, one_mul] at h3
  replace h1 := le_of_mul_le_mul_right h1 (by positivity)
  have h4 := fs_ad (le_of_mul_le_mul_right h2 (by positivity)) (le_of_mul_le_mul_right h3 (by positivity))
  have k : ξ * δ ^ 2 * (1 + e) ^ 2 = 1 + (A + B) := mul_left_cancel₀ (mul_ne_zero t0 (pow_ne_zero 3 x0)) (by linear_combination 2 * h + ξ * a + a')
  have u : ‖1 + e‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith), norm_one, max_eq_left (by linarith)]
  have s : ‖ξ * δ ^ 2‖ ≤ 1 := by
    have := fs_ad norm_one.le (h4.trans e1.le)
    rwa [← k, norm_mul, norm_pow, u, one_pow, mul_one] at this
  have s1 : ‖ξ * δ ^ 2 - 1‖ ≤ ε := by
    rw [show ξ * δ ^ 2 - 1 = A + B + -(ξ * δ ^ 2 * ((1 + (1 + e)) * e)) by linear_combination k]
    exact fs_ad h4 ((norm_neg _).trans_le (fs_mu s (fs_mu (fs_ad norm_one.le u.le) h1)))
  refine ⟨s1, ?_⟩
  rw [show δ * ξ ^ 2 * (1 + e) * δ ^ 3 - 1 = (ξ * δ ^ 2 + 1) * (ξ * δ ^ 2 - 1) + ξ * δ ^ 2 * (ξ * δ ^ 2 * e) by ring]
  exact fs_ad (fs_mu (fs_ad s norm_one.le) s1) (fs_mu s (fs_mu s h1))
end
theorem fs_holds : W.SmallTranslationNearOrigin := by
  rintro p hp F _ _ v - - p2 na vc ⟨a, b, c, d⟩ x y ξ η δ ε ⟨-, -, hy⟩ ⟨a1, -, hη⟩ x0 ga e1 d0 h1 h2 -
  obtain rfl : a = 1 := a1
  have t : ‖(2 : Qb p)‖ = 1 := by
    rw [← Nat.cast_two, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hp.out Nat.prime_two).2 p2
  have t' : v 2 = 1 := by rw [← t, ← vc, map_ofNat (algebraMap (Qb p) F)]
  simp only [Cubic.toPoly, Cubic.map, eval_add, eval_mul, eval_C, eval_pow, eval_X, map_one, one_mul] at hy hη
  have hη' := congrArg (algebraMap _ F) hη
  simp only [map_add, map_mul, map_pow] at hη'
  have r0 := v.pos x0
  have n1 := norm_pos_iff.2 d0
  have y0 : 0 < v y := v.pos fun o => by
    have := (cubic_coeff_mul_pow_le_of_abs_le vc ga 1 b c d (z := y ^ 2) (r := 0) (by rw [map_one, one_mul, hy]) (by simp [o])).1
    rw [norm_one, one_mul] at this
    exact (pow_pos r0 3).not_ge this
  have e0 : 0 ≤ ε := le_of_mul_le_mul_right (by rw [zero_mul]; exact le_trans (by positivity) h1) r0
  have M0 : 0 < max (v x) ‖ξ‖ := lt_max_of_lt_left r0
  have u0 : x - algebraMap _ F ξ ≠ 0 := fun o => by rw [← ga, o, map_zero] at M0; exact M0.false
  have k1 := h2 1
  have k2 := h2 (-1)
  simp only [Units.neg_smul, one_smul, map_neg, Algebra.smul_def, map_mul, map_ofNat, map_add, ph] at k1 k2
  generalize hE : ((y + algebraMap _ F η) / (x - algebraMap _ F ξ)) ^ 2 - 2 * x - (algebraMap _ F ξ + algebraMap _ F b) - 2 * algebraMap _ F δ * y = E at k1
  generalize hE' : ((y + -algebraMap _ F η) / (x - algebraMap _ F ξ)) ^ 2 - 2 * x - (algebraMap _ F ξ + algebraMap _ F b) - -(2 * algebraMap _ F δ * y) = E' at k2
  have q := congrArg (· * (x - algebraMap _ F ξ) ^ 2) hE
  have q' := congrArg (· * (x - algebraMap _ F ξ) ^ 2) hE'
  simp only [div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 u0)] at q q'
  obtain ⟨-, d1, -, d2⟩ := cubic_coeff_mul_pow_le_of_abs_le vc ga 0 (-δ) (2 * δ * ξ) (η - δ * ξ ^ 2) (z := algebraMap _ F η - algebraMap _ F δ * (x - algebraMap _ F ξ) ^ 2) (r := ε * (‖δ‖ * max (v x) ‖ξ‖ ^ 2))
    (by simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat, map_zero]; ring) (le_of_mul_le_mul_right (by
      have := congrArg v (show 2 * (2 * ((algebraMap _ F η - algebraMap _ F δ * (x - algebraMap _ F ξ) ^ 2) * y)) = (E + -E') * (x - algebraMap _ F ξ) ^ 2 by linear_combination q - q')
      rw [map_mul, map_mul, map_mul, map_mul, t', one_mul, one_mul, map_pow, ga] at this
      exact this.trans_le ((mul_le_mul_of_nonneg_right ((na _ _).trans (max_le k1 ((v.map_neg _).trans_le k2))) (by positivity)).trans_eq (by ring))) y0)
  obtain ⟨-, -, d3, d4⟩ := cubic_coeff_mul_pow_le_of_abs_le vc ga (-1) (3 * ξ) (c + 2 * b * ξ) (2 * d + c * ξ) (r := ε * max (v x) ‖ξ‖ ^ 2 * v x) rfl (by
    have := congrArg v (show 2 * (algebraMap _ F (-1 : Qb p) * x ^ 3 + algebraMap _ F (3 * ξ) * x ^ 2 + algebraMap _ F (c + 2 * b * ξ) * x + algebraMap _ F (2 * d + c * ξ)) = (E + E') * (x - algebraMap _ F ξ) ^ 2 by
      simp only [map_add, map_neg, map_mul, map_ofNat, map_one]; linear_combination q + q' - 2 * hy - 2 * hη')
    rw [map_mul v, map_mul v, t', one_mul, map_pow v, ga] at this
    refine this.trans_le ((mul_le_mul_of_nonneg_right (((na _ _).trans (max_le k1 k2)).trans ?_) (by positivity)).trans_eq (mul_right_comm _ _ _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_of_le_one_left r0.le e1.le)) e0)
  have l : v x ≤ ‖ξ‖ := by
    by_contra! o
    rw [max_eq_left o.le, norm_neg] at d1
    exact (mul_lt_of_lt_one_left (by positivity) e1).not_ge d1
  rw [max_eq_right l] at d2 d3 d4
  exact fs_end t (norm_pos_iff.1 (r0.trans_le l)) d0 hη e1 d2 (le_of_mul_le_mul_right d3 r0) (d4.trans ((mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by ring)))
end ProPGrothendieck.CurveTowers.U
