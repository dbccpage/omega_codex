import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.FrobeniusSquares
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.DihedralCocycleKernel
variable {p : ℕ} [Fact p.Prime]

theorem nlt_add {a b : Ql p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem norm_sub_lt_one₃ {a b : Ql p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]; exact nlt_add ha (by rwa [norm_neg])

theorem norm_rootOfUnity₃ {ζ : Ql p} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) : ‖ζ‖ = 1 := by
  have e : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 e

theorem pow_close {a b : Ql p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine nlt_add ?_ ?_
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) ih
    · rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)) h

theorem one_sub_pow_lt {u : Ql p} (hu : ‖u‖ ≤ 1) (h : ‖1 - u‖ < 1) (k : ℕ) : ‖1 - u ^ k‖ < 1 := by
  have := pow_close (a := 1) (b := u) (by simp) hu h k
  simpa using this

theorem natCast_norm_lt {n : ℕ} (h : ‖((n : ℕ) : Ql p)‖ < 1) : p ∣ n := by
  have e : ((n : ℕ) : Ql p) = ((n : ℚ_[p]) : Ql p) := by simp
  rw [e, PadicAlgCl.norm_extends] at h
  have h2 : ‖((n : ℤ) : ℚ_[p])‖ < 1 := by exact_mod_cast h
  rw [Padic.norm_intCast_lt_one_iff] at h2
  exact_mod_cast h2

theorem rootOfUnity_pow_prime_pow_eq_one_of_near_one {u : Ql p} {n : ℕ} (hn : 0 < n) (hu : u ^ n = 1) (h : ‖1 - u‖ < 1) :
    ∃ e : ℕ, u ^ p ^ e = 1 := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).ne_one
  refine ⟨e, ?_⟩
  set v := u ^ p ^ e with hv
  have hvn : v ^ n' = 1 := by rw [hv, ← pow_mul, hu]
  have hun : ‖u‖ ≤ 1 := (norm_rootOfUnity₃ hn hu).le
  have hv1 : ‖1 - v‖ < 1 := one_sub_pow_lt hun h _
  by_contra hne
  have hsum : ∑ i ∈ Finset.range n', v ^ i = 0 := by
    have e2 := geom_sum_mul v n'
    rw [hvn, sub_self] at e2
    rcases mul_eq_zero.1 e2 with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 h0) hne
  have hvv : ‖v‖ ≤ 1 := by rw [hv, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hun
  have hclose : ∀ k : ℕ, ‖∑ i ∈ Finset.range k, v ^ i - (k : Ql p)‖ < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have e3 : ∑ i ∈ Finset.range k, v ^ i + v ^ k - ((k + 1 : ℕ) : Ql p) =
          (∑ i ∈ Finset.range k, v ^ i - (k : Ql p)) + (v ^ k - 1) := by push_cast; ring
      rw [e3]
      refine nlt_add ih ?_
      rw [← norm_neg, neg_sub]; exact one_sub_pow_lt hvv hv1 k
  have := hclose n'
  rw [hsum, zero_sub, norm_neg] at this
  exact hn' (natCast_norm_lt this)

theorem geom_norm_le {w : Ql p} (hw : ‖w‖ ≤ 1) (k : ℕ) : ‖∑ i ∈ Finset.range k, w ^ i‖ ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw

theorem one_sub_pow_le {w : Ql p} (hw : ‖w‖ ≤ 1) (k : ℕ) : ‖1 - w ^ k‖ ≤ ‖1 - w‖ := by
  rw [← mul_neg_geom_sum, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (geom_norm_le hw k)

theorem norm_natCast_prime₄ : ‖((p : ℕ) : Ql p)‖ = (p : ℝ)⁻¹ := by
  have e : ((p : ℕ) : Ql p) = ((p : ℚ_[p]) : Ql p) := by simp
  rw [e, PadicAlgCl.norm_extends, Padic.norm_p]

theorem p_fixed (h7 : 7 ≤ p) {w : Ql p} (hw : w ^ p = 1) (hfix : ∀ γ : Γ p, γ (γ w) = w) : w = 1 := by
  by_contra hne
  have hprim : IsPrimitiveRoot w p := by
    have := IsPrimitiveRoot.orderOf w; rwa [orderOf_eq_prime hw hne] at this
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hwn : ‖w‖ = 1 := norm_rootOfUnity₃ hpp hw
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  have hγ : ∀ γ : Γ p, γ w = w ∨ γ w = w⁻¹ := by
    intro γ
    have hy : (γ w) ^ p = 1 := by rw [← map_pow, hw, map_one]
    obtain ⟨i, hi, hie⟩ := hprim.eq_pow_of_pow_eq_one hy
    have h2 : w ^ (i * i) = w := by
      have := hfix γ
      rw [← hie, map_pow, ← hie, ← pow_mul] at this
      exact this
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp at h2
      exact absurd h2.symm hne
    have hii : i * i = (i - 1) * (i + 1) + 1 := by
      cases i with
      | zero => omega
      | succ n => simp only [Nat.add_sub_cancel]; ring
    have h3 : w ^ ((i - 1) * (i + 1)) = 1 := by
      rw [hii, pow_succ] at h2
      exact (mul_eq_right₀ hw0).1 h2
    rw [hprim.pow_eq_one_iff_dvd] at h3
    rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).1 h3 with h4 | h4
    · left
      have : i - 1 = 0 := by
        by_contra h5; have := Nat.le_of_dvd (by omega) h4; omega
      have hi1 : i = 1 := by omega
      rw [← hie, hi1, pow_one]
    · right
      have : i + 1 = p := by
        have := Nat.le_of_dvd (by omega) h4
        rcases h4 with ⟨t, ht⟩
        rcases t with _ | _ | t
        · omega
        · omega
        · nlinarith
      rw [← hie]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, this, hw]
  set s := w + w⁻¹ with hs
  have hsfix : ∀ γ : Γ p, γ s = s := by
    intro γ
    rw [hs, map_add, map_inv₀]
    rcases hγ γ with h | h <;> rw [h]
    · rw [inv_inv, add_comm]
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed s).2 hsfix

  set N := ‖1 - w‖ with hN
  have hw1 : ‖w‖ ≤ 1 := hwn.le
  have hNp : N ^ (p - 1) = (p : ℝ)⁻¹ := by
    have hcyc := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim
    have he := congrArg (Polynomial.eval 1) hcyc
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at he
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
    have hn := congrArg norm he
    rw [norm_prod, norm_natCast_prime₄] at hn
    have hall : ∀ μ ∈ primitiveRoots p (Ql p), ‖1 - μ‖ = N := by
      intro μ hμ
      have hμp : IsPrimitiveRoot μ p := (mem_primitiveRoots hpp).1 hμ
      have hμn : ‖μ‖ ≤ 1 := (norm_rootOfUnity₃ hpp hμp.pow_eq_one).le
      apply le_antisymm
      · obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hμp.pow_eq_one
        rw [← hi]; exact one_sub_pow_le hw1 i
      · obtain ⟨i, -, hi⟩ := hμp.eq_pow_of_pow_eq_one hw
        rw [hN, ← hi]; exact one_sub_pow_le hμn i
    rw [Finset.prod_congr rfl hall, Finset.prod_const, hprim.card_primitiveRoots,
      Nat.totient_prime (Fact.out : p.Prime)] at hn
    exact hn.symm
  have hinv : ‖1 - w⁻¹‖ = N := by
    have e : 1 - w⁻¹ = -w⁻¹ * (1 - w) := by field_simp; ring
    rw [e, norm_mul, norm_neg, norm_inv, hwn, inv_one, one_mul]
  have hb : algebraMap ℚ_[p] (Ql p) (2 - x) = (1 - w) * (1 - w⁻¹) := by
    rw [map_sub, hx, hs, map_ofNat]; field_simp; ring
  have hb0 : (2 : ℚ_[p]) - x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb
    rcases mul_eq_zero.1 hb.symm with h | h
    · exact hne (sub_eq_zero.1 h).symm
    · exact hne (inv_eq_one.1 (sub_eq_zero.1 h).symm)
  have hnb : ‖(2 : ℚ_[p]) - x‖ = N * N := by
    have := congrArg norm hb
    rw [PadicAlgCl.norm_extends, norm_mul, hinv] at this
    exact this
  rw [Padic.norm_eq_zpow_neg_valuation hb0] at hnb
  set v := ((2 : ℚ_[p]) - x).valuation
  have hpow : ((p : ℝ) ^ (-v)) ^ (p - 1) = (p : ℝ) ^ (-2 : ℤ) := by
    rw [hnb, mul_pow, hNp, zpow_neg, zpow_ofNat]; ring
  rw [← zpow_natCast, ← zpow_mul] at hpow
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have heq := zpow_right_injective₀ (by linarith : (0 : ℝ) < p) hp1.ne' hpow
  have h6 : (6 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by omega
  rcases le_or_gt v 0 with hv | hv <;> nlinarith

theorem ppow_fixed (h7 : 7 ≤ p) (e : ℕ) :
    ∀ {u : Ql p}, u ^ p ^ e = 1 → (∀ γ : Γ p, γ (γ u) = u) → u = 1 := by
  induction e with
  | zero => intro u hu _; simpa using hu
  | succ e ih =>
    intro u hu hfix
    refine ih ?_ hfix
    apply p_fixed h7
    · rw [← pow_mul, ← pow_succ]; exact hu
    · intro γ; rw [map_pow, map_pow, hfix γ]

theorem rootOfUnity_pow_sq_sub_one_eq_one (h7 : 7 ≤ p) {ζ : Ql p} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1)
    (hfix : ∀ γ : Γ p, γ (γ ζ) = ζ) (γ₀ : Γ p) (h1 : ‖γ₀ ζ - ζ ^ p‖ < 1)
    (h2 : ‖γ₀ (γ₀ ζ) - (γ₀ ζ) ^ p‖ < 1) : ζ ^ (p ^ 2 - 1) = 1 := by
  have hn : ‖ζ‖ = 1 := norm_rootOfUnity₃ hm hζ
  rw [hfix γ₀] at h2
  have ha : ‖γ₀ ζ‖ = 1 := by rw [norm_gal]; exact hn
  have h3 : ‖(γ₀ ζ) ^ p - (ζ ^ p) ^ p‖ < 1 := pow_close ha.le (by rw [norm_pow, hn, one_pow]) h1 p
  have h4 : ‖ζ - ζ ^ (p ^ 2)‖ < 1 := by
    have e : ζ - ζ ^ (p ^ 2) = (ζ - (γ₀ ζ) ^ p) + ((γ₀ ζ) ^ p - (ζ ^ p) ^ p) := by rw [← pow_mul, ← sq]; ring
    rw [e]; exact nlt_add h2 h3
  have hp2 : ζ ^ (p ^ 2) = ζ * ζ ^ (p ^ 2 - 1) := by
    rw [← pow_succ']; congr 1
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  have hu1 : ‖1 - ζ ^ (p ^ 2 - 1)‖ < 1 := by
    rw [hp2] at h4
    have e : ζ - ζ * ζ ^ (p ^ 2 - 1) = ζ * (1 - ζ ^ (p ^ 2 - 1)) := by ring
    rwa [e, norm_mul, hn, one_mul] at h4
  have hum : (ζ ^ (p ^ 2 - 1)) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  obtain ⟨e, he⟩ := rootOfUnity_pow_prime_pow_eq_one_of_near_one hm hum hu1
  exact ppow_fixed h7 e he (fun γ => by rw [map_pow, map_pow, hfix γ])

end ArtinGaloisProofs.DihedralCocycleKernel
