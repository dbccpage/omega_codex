import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.CubicBezout
import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.ReductionAtInfinity

open Polynomial
noncomputable section
namespace MumfordTateTateForms.KE
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem kedlaya_reduction_combination {O : Type} [CommRing O] (Q S₁ S₂ R R₁ : O[X]) (c c' t₀ t₁ : O) (n : ℕ)
    (h1 : C c * R = R₁ * Q ^ n + 2 * derivative S₁ * Q - (2 * (n : O[X]) - 1) * S₁ * derivative Q)
    (h2 : C c' * R₁ = C t₀ + C t₁ * X + 2 * derivative S₂ * Q + S₂ * derivative Q) :
    C (c' * c) * R = (C t₀ + C t₁ * X) * Q ^ n + 2 * derivative (C c' * S₁ + S₂ * Q ^ n) * Q
      - (2 * (n : O[X]) - 1) * (C c' * S₁ + S₂ * Q ^ n) * derivative Q := by
  have hd : derivative (C c' * S₁ + S₂ * Q ^ n) * Q =
      C c' * derivative S₁ * Q + derivative S₂ * Q ^ (n + 1) + (n : O[X]) * S₂ * Q ^ n * derivative Q := by
    rcases n with _ | n
    · simp only [derivative_add, derivative_mul, derivative_C, pow_zero, derivative_one]; push_cast; ring
    · simp only [derivative_add, derivative_mul, derivative_C, derivative_pow_succ, map_add, map_natCast, map_one]
      push_cast; ring
  rw [C_mul]
  linear_combination C c' * h1 + Q ^ n * h2 - 2 * hd

theorem kedlaya_natCast_dvd_padicInt_pow (e N : ℕ) (h0 : 0 < N) (hN : N < p ^ (e + 1)) : (N : ℤ_[p]) ∣ (p : ℤ_[p]) ^ e := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0.ne' p hp.one_lt.ne'
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
  have hs : s ≤ e := by
    have h1 : p ^ s < p ^ (e + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hu0) hN
    have := (pow_lt_pow_iff_right₀ hp.one_lt).mp h1
    omega
  have hU : IsUnit (u : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    push_cast
    exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.cast_mul, Nat.cast_pow, pow_add]
  exact mul_dvd_mul_left _ hU.dvd

theorem kedlaya_isCoprime_cubic_derivative {O : Type} [CommRing O] [Nontrivial O] (a b : ℤ)
    (hu : IsUnit ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : O)) :
    IsCoprime (cq a b (X : O[X])) (derivative (cq a b (X : O[X]))) := by
  rw [(weierstrassCubic_monic_natDegree_derivative (O := O) a b).2.2.1]
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  have hw' : C w * (4 * (a : O[X]) ^ 3 + 27 * (b : O[X]) ^ 2) = 1 := by
    have := congrArg C hw
    rw [map_mul, map_one, map_intCast] at this
    push_cast at this
    exact this
  exact ⟨C w * (27 * (b : O[X]) - 18 * (a : O[X]) * X), C w * (6 * (a : O[X]) * X ^ 2 - 9 * (b : O[X]) * X + 4 * (a : O[X]) ^ 2),
    by linear_combination C w * cubic_derivative_bezout_discriminant (O := O[X]) a b X + hw'⟩

theorem kedlaya_isUnit_discriminant_padicInt (h : Good a b p) : IsUnit ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp fun hl => h.2 ((PadicInt.norm_int_lt_one_iff_dvd _).mp hl))

theorem kedlaya_isUnit_cubic_discriminant {F : Type} [Field F] [CharZero F] (h : Good a b p) :
    IsUnit ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) :=
  isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr fun h0 => h.2 (h0 ▸ dvd_zero _))

theorem kedlaya_padic_norm_two_eq_one (h : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := Padic.norm_natCast_eq_one_iff (p := p) (n := 2)
  push_cast at this
  rw [this, Nat.Prime.coprime_iff_not_dvd Fact.out]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)

theorem kedlaya_C_sub_half_mul_two {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ) :
    C ((n : F) - 1 / 2) * 2 = 2 * (n : F[X]) - 1 := by
  have : ((n : F) - 1 / 2) * 2 = 2 * n - 1 := by rw [sub_mul, div_mul_cancel₀ (1 : F) h2]; ring
  rw [← map_natCast (C (R := F)) n, ← C_ofNat, ← C_1, ← C_mul, ← C_mul, ← C_sub, this]

theorem kedlaya_reduction_unique (h : Good a b p) (n : ℕ) {R S U : ℚ_[p][X]} {t₀ t₁ u₀ u₁ : ℚ_[p]}
    (h1 : R = (C t₀ + C t₁ * X) * cq a b X ^ n + derivative S * cq a b X - C ((n : ℚ_[p]) - 1 / 2) * S * cq' a X)
    (h2 : R = (C u₀ + C u₁ * X) * cq a b X ^ n + derivative U * cq a b X - C ((n : ℚ_[p]) - 1 / 2) * U * cq' a X) :
    t₀ = u₀ ∧ t₁ = u₁ ∧ S = U := by
  have hQ := weierstrassCubic_monic_natDegree_derivative (O := ℚ_[p]) a b
  have hc := kedlaya_isCoprime_cubic_derivative (O := ℚ_[p]) a b (kedlaya_isUnit_cubic_discriminant h)
  have := red_uniq hQ.1 hQ.2.1 hc n (t₀ - u₀) (t₁ - u₁) (S - U) (by
    rw [hQ.2.2.1, derivative_sub, C_sub, C_sub]; linear_combination h2 - h1)
  exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2.1, sub_eq_zero.mp this.2.2⟩

theorem kedlaya_integral_reduction (h : Good a b p) (n m e e' : ℕ) (he : 2 * n ≤ p ^ (e + 1)) (he' : 2 * m + 1 < p ^ (e' + 1))
    (R : ℤ_[p][X]) (hR : R.natDegree ≤ 3 * n + (m + 1)) : ∃ (S : ℤ_[p][X]) (t₀ t₁ : ℤ_[p]),
    S.natDegree ≤ 3 * n + m ∧ C ((p : ℤ_[p]) ^ e' * (p : ℤ_[p]) ^ e) * R = (C t₀ + C t₁ * X) * cq a b X ^ n +
      2 * derivative S * cq a b X - (2 * (n : ℤ_[p][X]) - 1) * S * derivative (cq a b X) := by
  have hQ := weierstrassCubic_monic_natDegree_derivative (O := ℤ_[p]) a b
  have hc := kedlaya_isCoprime_cubic_derivative (O := ℤ_[p]) a b (kedlaya_isUnit_discriminant_padicInt h)
  obtain ⟨S₁, R₁, hS₁, hR₁, h1⟩ := red_zero hQ.1 hQ.2.1 hc n m ((p : ℤ_[p]) ^ e)
    (fun j hj => by
      have := kedlaya_natCast_dvd_padicInt_pow (p := p) e (2 * j + 1) (by omega) (by omega); push_cast at this; exact this) R hR
  have h2u : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    have := kedlaya_padic_norm_two_eq_one h.1; push_cast; exact this
  obtain ⟨S₂, t₀, t₁, hS₂, h2⟩ := red_inf h2u hQ.1 hQ.2.1 m ((p : ℤ_[p]) ^ e')
    (fun j hj => by
      have := kedlaya_natCast_dvd_padicInt_pow (p := p) e' (2 * j + 1) (by omega) (by omega); push_cast at this; exact this) R₁ hR₁
  refine ⟨C ((p : ℤ_[p]) ^ e') * S₁ + S₂ * cq a b X ^ n, t₀, t₁, ?_, kedlaya_reduction_combination _ _ _ _ _ _ _ _ _ n h1 h2⟩
  have hpow : (cq a b (X : ℤ_[p][X]) ^ n).natDegree ≤ n * 3 := by
    have := natDegree_pow_le (p := cq a b (X : ℤ_[p][X])) (n := n); rwa [hQ.2.1] at this
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega)) ?_)
  exact natDegree_mul_le.trans (by omega)

theorem red_bd (h : Good a b p) (n m e e' : ℕ) (he : 2 * n ≤ p ^ (e + 1)) (he' : 2 * m + 1 < p ^ (e' + 1)) (R : ℚ_[p][X])
    (hR : R.natDegree ≤ 3 * n + (m + 1)) (B : ℝ) (hB : ∀ d, ‖R.coeff d‖ ≤ B) : ∃ (S : ℚ_[p][X]) (t₀ t₁ : ℚ_[p]),
      S.natDegree ≤ 3 * n + m ∧ (∀ d, ‖S.coeff d‖ ≤ B * p ^ (e + e')) ∧ ‖t₀‖ ≤ B * p ^ (e + e') ∧ ‖t₁‖ ≤ B * p ^ (e + e') ∧
      R = (C t₀ + C t₁ * X) * cq a b X ^ n + derivative S * cq a b X - C ((n : ℚ_[p]) - 1 / 2) * S * cq' a X := by
  classical
  have hQ := weierstrassCubic_monic_natDegree_derivative (O := ℚ_[p]) a b
  by_cases hR0 : R = 0
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    refine ⟨0, 0, 0, by simp, fun d => by simp; positivity, by simp; positivity, by simp; positivity, by subst hR0; simp⟩
  obtain ⟨d₀, hd₀, hmax⟩ := R.support.exists_max_image (fun d => ‖R.coeff d‖) (nonempty_support_iff.mpr hR0)
  set x := R.coeff d₀ with hxdef
  have hx : x ≠ 0 := mem_support_iff.mp hd₀
  have hle : ∀ d, ‖R.coeff d‖ ≤ ‖x‖ := fun d => by
    by_cases hd : d ∈ R.support
    · exact hmax d hd
    · rw [notMem_support_iff.mp hd, norm_zero]; exact norm_nonneg _
  have hlift : C x⁻¹ * R ∈ lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [lifts_iff_coeff_lifts]
    intro d
    refine ⟨⟨x⁻¹ * R.coeff d, ?_⟩, by rw [coeff_C_mul]; rfl⟩
    rw [norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hle d) (norm_nonneg _)
  obtain ⟨R', hR'm, hR'd⟩ := exists_natDegree_eq_of_mem_lifts hlift
  rw [natDegree_C_mul (inv_ne_zero hx)] at hR'd
  obtain ⟨S', u₀, u₁, hS'd, heq⟩ := kedlaya_integral_reduction h n m e e' he he' R' (hR'd ▸ hR)
  set f := PadicInt.Coe.ringHom (p := p) with hf
  have hQm : (cq a b (X : ℤ_[p][X])).map f = cq a b X := by simp [cq]
  have heq' := congrArg (Polynomial.map f) heq
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_C, map_X,
    hR'm, ← derivative_map, hQm, Polynomial.map_ofNat, Polynomial.map_natCast, Polynomial.map_one, map_mul, map_pow,
    map_natCast] at heq'
  rw [hQ.2.2.1] at heq'
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc0 : (p : ℚ_[p]) ^ e' * (p : ℚ_[p]) ^ e ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hp0)
  set k : ℚ_[p] := x / ((p : ℚ_[p]) ^ e' * (p : ℚ_[p]) ^ e) with hkdef
  have hk : ‖k‖ ≤ B * (p : ℝ) ^ (e + e') := by
    have : ‖k‖ = ‖x‖ * (p : ℝ) ^ (e + e') := by
      rw [hkdef, norm_div, norm_mul, norm_pow, norm_pow, Padic.norm_p, inv_pow, inv_pow, ← mul_inv,
        div_inv_eq_mul, ← pow_add, add_comm e' e]
    rw [this]; exact mul_le_mul_of_nonneg_right (hB d₀) (by positivity)
  have hf1 : ∀ z : ℤ_[p], ‖f z‖ ≤ 1 := fun z => PadicInt.norm_le_one z
  refine ⟨C (k * 2) * S'.map f, k * f u₀, k * f u₁, ?_, fun d => ?_, ?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hS'd)
  · rw [coeff_C_mul, coeff_map, norm_mul, norm_mul, kedlaya_padic_norm_two_eq_one h.1, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf1 _)).trans hk
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hf1 _)).trans hk
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hf1 _)).trans hk
  · have hk1 : k * ((p : ℚ_[p]) ^ e' * (p : ℚ_[p]) ^ e) * x⁻¹ = 1 := by rw [hkdef]; field_simp
    have hcx : C k * ((p : ℚ_[p][X]) ^ e' * (p : ℚ_[p][X]) ^ e) * C x⁻¹ = 1 := by
      rw [← map_natCast (C (R := ℚ_[p])), ← C_pow, ← C_pow, ← C_mul, ← C_mul, ← C_mul, hk1, C_1]
    rw [derivative_C_mul, C_mul, C_mul, C_mul, C_ofNat]
    linear_combination C k * heq' - R * hcx + C k * S'.map f * cq' a X * kedlaya_C_sub_half_mul_two (F := ℚ_[p]) two_ne_zero n

theorem frob_dvd (a b : ℤ) (p : ℕ) [Fact p.Prime] : ∃ E : ℤ[X], E.natDegree ≤ 3 * p ∧
    ∀ (S : Type) [CommRing S] (x : S), cq a b (x ^ p) - cq a b x ^ p = p * aeval x E := by
  have hp := (Fact.out : p.Prime)
  have hQ := weierstrassCubic_monic_natDegree_derivative (O := ℤ) a b
  have hx : cq a b ((X : ℤ[X]) ^ p) = expand ℤ p (cq a b X) := by simp [cq]
  set F : ℤ[X] := cq a b ((X : ℤ[X]) ^ p) - cq a b X ^ p with hF
  have hmap : F.map (Int.castRingHom (ZMod p)) = 0 := by
    rw [hF, hx, Polynomial.map_sub, map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self]
  have hdvd : C (p : ℤ) ∣ F := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) hmap
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  obtain ⟨E, hE⟩ := hdvd
  refine ⟨E, ?_, fun S _ x => ?_⟩
  · have h1 : F.natDegree ≤ 3 * p := by
      rw [hF, hx]
      refine (natDegree_sub_le _ _).trans (max_le (le_of_eq ?_) (natDegree_pow_le.trans (le_of_eq ?_)))
      · rw [natDegree_expand, hQ.2.1, mul_comm]
      · rw [hQ.2.1, mul_comm]
    rwa [hE, natDegree_C_mul (by exact_mod_cast hp.ne_zero)] at h1
  · have := congrArg (aeval x) hE
    rw [hF] at this
    simpa [cq] using this

theorem norm_choose (h : p ≠ 2) (k : ℕ) : ‖Ring.choose (-1 / 2 : ℚ_[p]) k‖ ≤ 1 := by
  have h2 := kedlaya_padic_norm_two_eq_one (p := p) h
  have hw : ‖(-1 / 2 : ℚ_[p])‖ ≤ 1 := by rw [norm_div, norm_neg, norm_one, h2]; norm_num
  obtain ⟨w, hw'⟩ : ∃ w : ℤ_[p], PadicInt.Coe.ringHom w = (-1 / 2 : ℚ_[p]) := ⟨⟨-1 / 2, hw⟩, rfl⟩
  have := Ring.map_choose (PadicInt.Coe.ringHom (p := p)) w k
  rw [hw'] at this
  rw [← this]
  exact PadicInt.norm_le_one _

theorem kedlaya_norm_coeff_binomial_term_le (h : Good a b p) (k j : ℕ) :
    (C ((p : ℚ_[p]) * Ring.choose (-1 / 2 : ℚ_[p]) k) * X ^ j * (cq a b (X ^ p) - cq a b X ^ p) ^ k).natDegree
      ≤ j + k * (3 * p) ∧ ∀ d, ‖(C ((p : ℚ_[p]) * Ring.choose (-1 / 2 : ℚ_[p]) k) * X ^ j *
      (cq a b (X ^ p) - cq a b X ^ p) ^ k).coeff d‖ ≤ ((p : ℝ) ^ (k + 1))⁻¹ := by
  obtain ⟨E, hEd, hE⟩ := frob_dvd a b p
  have h2 : (cq a b (X ^ p) - cq a b X ^ p : ℚ_[p][X]) = C (p : ℚ_[p]) * E.map (Int.castRingHom ℚ_[p]) := by
    rw [hE (ℚ_[p][X]) X, map_natCast, aeval_def]
    congr 1
  have h3 : C ((p : ℚ_[p]) * Ring.choose (-1 / 2 : ℚ_[p]) k) * X ^ j * (cq a b (X ^ p) - cq a b X ^ p) ^ k =
      C ((p : ℚ_[p]) ^ (k + 1) * Ring.choose (-1 / 2 : ℚ_[p]) k) * (X ^ j * E ^ k).map (Int.castRingHom ℚ_[p]) := by
    rw [h2, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, map_X, C_mul, C_mul, C_pow, mul_pow]; ring
  rw [h3]
  constructor
  · refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (natDegree_mul_le.trans ?_))
    have h4 := natDegree_pow_le (p := E) (n := k)
    have h5 : k * E.natDegree ≤ k * (3 * p) := Nat.mul_le_mul_left k hEd
    have h6 := natDegree_X_pow_le (R := ℤ) j
    omega
  · intro d
    rw [coeff_C_mul, coeff_map, norm_mul, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have h7 := norm_choose (p := p) h.1 k
    have h8 : ‖(Int.castRingHom ℚ_[p]) ((X ^ j * E ^ k).coeff d)‖ ≤ 1 := by
      rw [eq_intCast]; exact Padic.norm_int_le_one _
    have h9 : (0 : ℝ) ≤ ((p : ℝ) ^ (k + 1))⁻¹ := by positivity
    exact (mul_le_mul (mul_le_of_le_one_right h9 h7) h8 (norm_nonneg _) h9).trans_eq (mul_one _)

theorem kedlaya_two_mul_add_one_le_three_pow (k : ℕ) : 2 * k + 1 ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem kedlaya_four_mul_add_three_le_three_pow (j : ℕ) : 4 * j + 3 ≤ 3 ^ (j + 2) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ]; omega

theorem kedlaya_two_mul_pole_order_le_pow_succ (hp3 : 3 ≤ p) (k : ℕ) : 2 * (p * k + p / 2) ≤ p ^ (k + 1) := by
  have h1 : 2 * k + 1 ≤ p ^ k := (kedlaya_two_mul_add_one_le_three_pow k).trans (Nat.pow_le_pow_left hp3 k)
  have h2 : p * (2 * k + 1) ≤ p * p ^ k := Nat.mul_le_mul_left p h1
  have h3 : p * (2 * k + 1) = 2 * (p * k) + p := by ring
  rw [pow_succ']; omega

theorem kedlaya_two_mul_pole_order_le_pow_half (hp3 : 3 ≤ p) (k : ℕ) : 2 * (p * k + p / 2) ≤ p ^ (k / 2 + 2 + 1) := by
  have h0 : 2 * k + 1 ≤ 4 * (k / 2) + 3 := by omega
  have h1 : 2 * k + 1 ≤ p ^ (k / 2 + 2) := h0.trans ((kedlaya_four_mul_add_three_le_three_pow (k / 2)).trans (Nat.pow_le_pow_left hp3 _))
  have h2 : p * (2 * k + 1) ≤ p * p ^ (k / 2 + 2) := Nat.mul_le_mul_left p h1
  have h3 : p * (2 * k + 1) = 2 * (p * k) + p := by ring
  rw [pow_succ']; omega

theorem kedlaya_four_mul_add_one_lt_cube (hp3 : 3 ≤ p) : 2 * (2 * p) + 1 < p ^ (2 + 1) := by
  have : p ^ (2 + 1) = p * p * p := by ring
  rw [this]; nlinarith

theorem kedlaya_inv_pow_mul_pow_le_div (hp : 1 ≤ p) (k : ℕ) :
    ((p : ℝ) ^ (k + 1))⁻¹ * (p : ℝ) ^ (k / 2 + 2 + 2) ≤ (p : ℝ) ^ (4 * p) / (p : ℝ) ^ (k / 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast hp) (by omega)

theorem kedlaya_exists_reduction_of_binomial_term (h : Good a b p) (k : ℕ) (i : Fin 2) : ∃ (S : ℚ_[p][X]) (t₀ t₁ : ℚ_[p]),
    S.natDegree ≤ 4 * p * (k + 1) ∧ (∀ d, ‖S.coeff d‖ ≤ (p : ℝ) ^ (4 * p) / (p : ℝ) ^ (k / 2)) ∧
    ‖t₀‖ ≤ (p : ℝ) ^ (4 * p) / (p : ℝ) ^ (k / 2) ∧ ‖t₁‖ ≤ (p : ℝ) ^ (4 * p) / (p : ℝ) ^ (k / 2) ∧
    (i = 0 → (∀ d, ‖S.coeff d‖ ≤ (p : ℝ)⁻¹) ∧ ‖t₀‖ ≤ (p : ℝ)⁻¹ ∧ ‖t₁‖ ≤ (p : ℝ)⁻¹) ∧
    C ((p : ℚ_[p]) * Ring.choose (-1 / 2 : ℚ_[p]) k) * X ^ (p * i.1 + (p - 1)) * (cq a b (X ^ p) - cq a b X ^ p) ^ k =
      (C t₀ + C t₁ * X) * cq a b X ^ (p * k + p / 2) + derivative S * cq a b X -
        C (((p * k + p / 2 : ℕ) : ℚ_[p]) - 1 / 2) * S * cq' a X := by
  have hp := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by have := hp.two_le; have := h.1; omega
  obtain ⟨hRd, hRb⟩ := kedlaya_norm_coeff_binomial_term_le h k (p * i.1 + (p - 1))
  have hi : p * i.1 ≤ p := by
    have : i.1 ≤ 1 := by have := i.isLt; omega
    calc p * i.1 ≤ p * 1 := Nat.mul_le_mul_left p this
      _ = p := mul_one p
  have hk3 : k * (3 * p) = 3 * (p * k) := by ring
  obtain ⟨S, t₀, t₁, hSd, hSb, ht₀, ht₁, heq⟩ := red_bd h (p * k + p / 2) (2 * p) (k / 2 + 2) 2
    (kedlaya_two_mul_pole_order_le_pow_half hp3 k) (kedlaya_four_mul_add_one_lt_cube hp3) _ (by omega) _ hRb
  have hpw := kedlaya_inv_pow_mul_pow_le_div (p := p) (by omega) k
  have h4p : 4 * p * (k + 1) = 4 * (p * k) + 4 * p := by ring
  refine ⟨S, t₀, t₁, hSd.trans (by omega), fun d => (hSb d).trans hpw, ht₀.trans hpw, ht₁.trans hpw,
    fun hi0 => ?_, heq⟩
  subst hi0
  have hRd0 : (C ((p : ℚ_[p]) * Ring.choose (-1 / 2 : ℚ_[p]) k) * X ^ (p * (0 : Fin 2).1 + (p - 1)) *
      (cq a b (X ^ p) - cq a b X ^ p) ^ k).natDegree ≤ 3 * (p * k + p / 2) + (0 + 1) := by
    simp only [Fin.val_zero, mul_zero, zero_add] at hRd ⊢; omega
  obtain ⟨S₀, u₀, u₁, -, hS₀b, hu₀, hu₁, heq₀⟩ := red_bd h (p * k + p / 2) 0 k 0
    (kedlaya_two_mul_pole_order_le_pow_succ hp3 k) (by simpa using hp.one_lt) _ hRd0 _ hRb
  have hpk : ((p : ℝ) ^ (k + 1))⁻¹ * (p : ℝ) ^ (k + 0) = (p : ℝ)⁻¹ := by
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [add_zero, pow_succ]; field_simp
  obtain ⟨e0, e1, eS⟩ := kedlaya_reduction_unique h _ heq heq₀
  subst e0 e1 eS
  exact ⟨fun d => (hS₀b d).trans hpk.le, hu₀.trans hpk.le, hu₁.trans hpk.le⟩

theorem kedlaya_ratCast_reduction_coeff_eq (h : Good a b p) (k : ℕ) (i : Fin 2) {tq : Fin 2 → ℚ} {t₀ t₁ : ℚ_[p]} {S : ℚ_[p][X]}
    (hr : Red (cq a b (X : ℚ[X])) (p * k + p / 2) (C ((p : ℚ) * Ring.choose (-1 / 2 : ℚ) k) *
      X ^ (p * i.1 + (p - 1)) * (expand ℚ p (cq a b X) - cq a b X ^ p) ^ k) tq)
    (he : C ((p : ℚ_[p]) * Ring.choose (-1 / 2 : ℚ_[p]) k) * X ^ (p * i.1 + (p - 1)) *
      (cq a b (X ^ p) - cq a b X ^ p) ^ k = (C t₀ + C t₁ * X) * cq a b X ^ (p * k + p / 2) +
        derivative S * cq a b X - C (((p * k + p / 2 : ℕ) : ℚ_[p]) - 1 / 2) * S * cq' a X) :
    ((tq 0 : ℚ) : ℚ_[p]) = t₀ ∧ ((tq 1 : ℚ) : ℚ_[p]) = t₁ := by
  obtain ⟨Sq, hSq⟩ := hr
  have hQ := weierstrassCubic_monic_natDegree_derivative (O := ℚ) a b
  rw [hQ.2.2.1] at hSq
  have hm := congrArg (Polynomial.map (Rat.castHom ℚ_[p])) hSq
  have hQm : (cq a b (X : ℚ[X])).map (Rat.castHom ℚ_[p]) = cq a b X := by simp [cq]
  have hQ'm : (cq' a (X : ℚ[X])).map (Rat.castHom ℚ_[p]) = cq' a X := by simp [cq']
  have hexp : (expand ℚ p (cq a b (X : ℚ[X]))).map (Rat.castHom ℚ_[p]) = cq a b (X ^ p) := by
    rw [map_expand, hQm]; simp [cq]
  have hch : (Rat.castHom ℚ_[p]) (Ring.choose (-1 / 2 : ℚ) k) = Ring.choose (-1 / 2 : ℚ_[p]) k := by
    rw [Ring.map_choose]; simp
  have hc1 : (Rat.castHom ℚ_[p]) ((p : ℚ) * Ring.choose (-1 / 2 : ℚ) k) = (p : ℚ_[p]) * Ring.choose (-1 / 2 : ℚ_[p]) k := by
    rw [map_mul, map_natCast, hch]
  have hc2 : (Rat.castHom ℚ_[p]) (((p * k + p / 2 : ℕ) : ℚ) - 1 / 2) = ((p * k + p / 2 : ℕ) : ℚ_[p]) - 1 / 2 := by
    rw [map_sub, map_natCast, map_div₀, map_one, map_ofNat]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_C, map_X,
    ← derivative_map, hQm, hQ'm, hexp, hc1, hc2] at hm
  have := kedlaya_reduction_unique h (p * k + p / 2) hm he
  exact ⟨this.1, this.2.1⟩

theorem kedlaya_exists_rat_reduction (h : Good a b p) (n : ℕ) (R : ℚ[X]) : ∃ t : Fin 2 → ℚ, Red (cq a b (X : ℚ[X])) n R t := by
  have hQ := weierstrassCubic_monic_natDegree_derivative (O := ℚ) a b
  have hc := kedlaya_isCoprime_cubic_derivative (O := ℚ) a b (kedlaya_isUnit_cubic_discriminant h)
  have hu : ∀ j : ℕ, (2 * j + 1 : ℚ) ∣ 1 := fun j => (isUnit_iff_ne_zero.mpr (by positivity)).dvd
  obtain ⟨S₁, R₁, -, hR₁, h1⟩ := red_zero hQ.1 hQ.2.1 hc n R.natDegree 1 (fun j _ => hu j) R (by omega)
  obtain ⟨S₂, t₀, t₁, -, h2⟩ := red_inf (isUnit_iff_ne_zero.mpr two_ne_zero) hQ.1 hQ.2.1 R.natDegree 1
    (fun j _ => hu j) R₁ hR₁
  have h3 := kedlaya_reduction_combination _ _ _ _ _ _ _ _ _ n h1 h2
  have hC1 : (C (1 * 1 : ℚ)) = 1 := by rw [mul_one, C_1]
  refine ⟨![t₀, t₁], C 2 * (C 1 * S₁ + S₂ * cq a b X ^ n), ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [derivative_C_mul, C_ofNat]
  linear_combination h3 - R * hC1 + (C 1 * S₁ + S₂ * cq a b X ^ n) * derivative (cq a b X) * kedlaya_C_sub_half_mul_two (F := ℚ) two_ne_zero n

theorem exists_kedlaya_binomialSeriesReduction (h : Good a b p) : ∃ K : BinomialSeriesReduction a b p, ∀ T, IsFr (cq a b X) p T ↔ T = K.T := by
  have hp := (Fact.out : p.Prime)
  choose S t₀ t₁ hdeg hbd hb0 hb1 hz heq using kedlaya_exists_reduction_of_binomial_term (a := a) (b := b) h
  set t : ℕ → Matrix (Fin 2) (Fin 2) ℚ_[p] := fun k i => ![t₀ k i, t₁ k i] with htdef
  have htb : ∀ k i j, ‖t k i j‖ ≤ (p : ℝ) ^ (4 * p) / (p : ℝ) ^ (k / 2) := by
    intro k i j; fin_cases j
    · exact hb0 k i
    · exact hb1 k i
  have hsum : ∀ i j, Summable (fun k => t k i j) := by
    intro i j
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    apply squeeze_zero_norm (fun k => htb k i j)
    have hd2 : Filter.Tendsto (fun k : ℕ => k / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun k hk => by omega⟩
    have h1 : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k / 2)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).comp hd2
    have h2 := h1.const_mul ((p : ℝ) ^ (4 * p))
    rw [mul_zero] at h2
    refine h2.congr (fun k => ?_)
    simp [div_eq_mul_inv, inv_pow]
  have hmt : ∀ k i (tq : Fin 2 → ℚ), Red (cq a b (X : ℚ[X])) (p * k + p / 2) (C ((p : ℚ) * Ring.choose (-1 / 2 : ℚ) k) *
      X ^ (p * i.1 + (p - 1)) * (expand ℚ p (cq a b X) - cq a b X ^ p) ^ k) tq →
      ∀ j, ((tq j : ℚ) : ℚ_[p]) = t k i j := by
    intro k i tq hr j
    have := kedlaya_ratCast_reduction_coeff_eq h k i hr (heq k i)
    fin_cases j
    · exact this.1
    · exact this.2
  refine ⟨⟨fun i j => ∑' k, t k i j, t, S, 4 * p, fun k i => heq k i, fun i j => (hsum i j).hasSum, hdeg, hbd,
    fun k => ⟨(hz k 0 rfl).1, fun j => ?_⟩⟩, fun T => ?_⟩
  · fin_cases j
    · exact (hz k 0 rfl).2.1
    · exact (hz k 0 rfl).2.2
  · constructor
    · rintro ⟨tq, hred, hs⟩
      ext i j
      have hf : (fun k => ((tq k i j : ℚ) : ℚ_[p])) = fun k => t k i j := funext fun k => hmt k i _ (hred k i) j
      have := hs i j
      rw [hf] at this
      exact this.unique (hsum i j).hasSum
    · rintro rfl
      choose tq htq using fun k (i : Fin 2) => kedlaya_exists_rat_reduction h (p * k + p / 2) (C ((p : ℚ) * Ring.choose (-1 / 2 : ℚ) k) *
        X ^ (p * i.1 + (p - 1)) * (expand ℚ p (cq a b X) - cq a b X ^ p) ^ k)
      refine ⟨fun k i => tq k i, fun k i => htq k i, fun i j => ?_⟩
      have hf : (fun k => ((tq k i j : ℚ) : ℚ_[p])) = fun k => t k i j := funext fun k => hmt k i _ (htq k i) j
      show HasSum (fun k => ((tq k i j : ℚ) : ℚ_[p])) (∑' k, t k i j)
      rw [hf]; exact (hsum i j).hasSum


end MumfordTateTateForms.KE
