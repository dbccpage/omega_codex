import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.IdeleDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity

theorem cpow_eq (p : ℕ) (hp : 0 < p) (t : ℝ) (M : ℕ) :
    ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ M = Complex.exp ((M * t * Real.log p : ℝ) * Complex.I) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hp', ← Complex.exp_nat_mul]
  congr 1
  have : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [this]; push_cast; ring

theorem exists_int {p : ℕ} (hp : 0 < p) {t : ℝ} {M : ℕ} (h : ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ M = 1) :
    ∃ n : ℤ, (M * t * Real.log p : ℝ) = n * (2 * Real.pi) := by
  rw [cpow_eq p hp, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  rw [Complex.log_re, Complex.norm_natCast] at this
  linarith [this]

theorem pow_eq_of_log {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {a b : ℤ} (h : Real.log p * a = Real.log q * b)
    (hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) : p ^ a.natAbs = q ^ b.natAbs := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e : Real.log ((p : ℝ) ^ a) = Real.log ((q : ℝ) ^ b) := by
    rw [Real.log_zpow, Real.log_zpow]; linarith [h]
  have e2 : (p : ℝ) ^ a = (q : ℝ) ^ b :=
    Real.log_injOn_pos (zpow_pos hp' a) (zpow_pos hq' b) e
  have e3 : (p : ℝ) ^ a.natAbs = (q : ℝ) ^ b.natAbs := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha.le
      have hb' : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb.le
      rw [← zpow_natCast, ← zpow_natCast, ha', hb', e2]
    · have ha' : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos ha.le
      have hb' : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hb.le
      rw [← zpow_natCast, ← zpow_natCast, ha', hb', zpow_neg, zpow_neg, e2]
  exact_mod_cast e3

theorem t_zero (t : ℝ) (M : ℕ) (hM : 0 < M) (S : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ M = 1) : t = 0 := by
  obtain ⟨p, hpS, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have notin : ∀ x, S.sup id + 1 ≤ x → x ∉ S := fun x hx hS => by
    have := Finset.le_sup (f := id) hS; simp at this; omega
  obtain ⟨n, hn⟩ := exists_int hp.pos (h p hp (notin p hpS))
  obtain ⟨m, hm⟩ := exists_int hq.pos (h q hq (notin q (by omega)))
  by_contra ht
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hMt : (M : ℝ) * t ≠ 0 := mul_ne_zero (by exact_mod_cast hM.ne') ht
  have hpi : 0 < 2 * Real.pi := by positivity
  have key : Real.log p * m = Real.log q * n := by
    have : (M * t * Real.log p) * (m * (2 * Real.pi)) = (M * t * Real.log q) * (n * (2 * Real.pi)) := by
      rw [hn, hm]; ring
    have h2 : (M * t) * (2 * Real.pi) ≠ 0 := mul_ne_zero hMt hpi.ne'
    have h3 : (M * t) * (2 * Real.pi) * (Real.log p * m) = (M * t) * (2 * Real.pi) * (Real.log q * n) := by
      linear_combination this
    exact mul_left_cancel₀ h2 h3
  have hsign : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0) := by
    rcases lt_or_gt_of_ne ht with h | h
    · right
      have h1 : (n : ℝ) * (2 * Real.pi) < 0 := by rw [← hn]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by exact_mod_cast hM) h) hlp
      have h2 : (m : ℝ) * (2 * Real.pi) < 0 := by rw [← hm]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by exact_mod_cast hM) h) hlq
      exact ⟨by exact_mod_cast (neg_of_mul_neg_left h2 hpi.le), by exact_mod_cast (neg_of_mul_neg_left h1 hpi.le)⟩
    · left
      have h1 : 0 < (n : ℝ) * (2 * Real.pi) := by rw [← hn]; positivity
      have h2 : 0 < (m : ℝ) * (2 * Real.pi) := by rw [← hm]; positivity
      exact ⟨by exact_mod_cast (pos_of_mul_pos_left h2 hpi.le), by exact_mod_cast (pos_of_mul_pos_left h1 hpi.le)⟩
  have e := pow_eq_of_log hp.pos hq.pos key hsign
  have hm0 : m.natAbs ≠ 0 := by rcases hsign with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hdvd : p ∣ q ^ n.natAbs := by rw [← e]; exact dvd_pow_self p hm0
  have := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hdvd)
  omega

end ArtinGaloisProofs.WeakInductionTransitivity
