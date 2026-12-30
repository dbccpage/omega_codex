import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

open MvPowerSeries

section PowerSeriesFrobeniusModP

variable {R : Type*} [CommRing R]

theorem sum_pow_prime_pow (p : ℕ) (hp : p.Prime) (e : ℕ) {ι : Type*} (s : Finset ι)
    (x : ι → R) : ∃ r : R, (∑ i ∈ s, x i) ^ (p ^ e) = ∑ i ∈ s, x i ^ (p ^ e) + p * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow (pow_ne_zero e hp.ne_zero)]⟩
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := exists_add_pow_prime_pow_eq hp (x a) (∑ i ∈ s, x i) e
    refine ⟨r + x a * (∑ i ∈ s, x i) * r', ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr', hr]
    ring

theorem coeff_mul_agree {σ : Type*} (J : σ →₀ ℕ) {A A' B B' : MvPowerSeries σ R}
    (hA : ∀ K ≤ J, coeff K A = coeff K A') (hB : ∀ K ≤ J, coeff K B = coeff K B') :
    ∀ K ≤ J, coeff K (A * B) = coeff K (A' * B') := by
  classical
  intro K hK
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1 ≤ K := by rw [← hx]; exact le_self_add
  have h2 : x.2 ≤ K := by rw [← hx]; exact le_add_self
  rw [hA _ (h1.trans hK), hB _ (h2.trans hK)]

theorem coeff_pow_agree {σ : Type*} (J : σ →₀ ℕ) {A A' : MvPowerSeries σ R}
    (hA : ∀ K ≤ J, coeff K A = coeff K A') (n : ℕ) :
    ∀ K ≤ J, coeff K (A ^ n) = coeff K (A' ^ n) := by
  induction n with
  | zero => intro K _; simp
  | succ n ih => rw [pow_succ, pow_succ]; exact coeff_mul_agree J ih hA

theorem frobenius_coeff_pow_prime_pow_mod_p (p : ℕ) (hp : p.Prime) (e : ℕ) {σ : Type*} (F : MvPowerSeries σ R) :
    (∀ I, ∃ r : R, coeff (p ^ e • I) (F ^ (p ^ e)) = coeff I F ^ (p ^ e) + p * r) ∧
    (∀ J, (∀ I, p ^ e • I ≠ J) → ∃ r : R, coeff J (F ^ (p ^ e)) = p * r) := by
  classical
  have hq : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have gen : ∀ J : σ →₀ ℕ, ∃ r : R, coeff J (F ^ (p ^ e)) =
      ∑ I ∈ Finset.Iic J, (if p ^ e • I = J then coeff I F ^ (p ^ e) else 0) + p * r := by
    intro J
    set P : MvPowerSeries σ R := ∑ I ∈ Finset.Iic J, monomial I (coeff I F) with hP
    have hagree : ∀ K ≤ J, coeff K F = coeff K P := by
      intro K hK
      rw [hP, map_sum]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_Iic, hK]
    obtain ⟨r, hr⟩ := sum_pow_prime_pow p hp e (Finset.Iic J) (fun I => monomial I (coeff I F))
    refine ⟨coeff J r, ?_⟩
    rw [coeff_pow_agree J hagree _ J le_rfl, hP, hr, map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun I _ => ?_
      rw [monomial_pow, coeff_monomial]
      by_cases h : p ^ e • I = J
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    · rw [← map_natCast (C (σ := σ) (R := R)) p, coeff_C_mul]
  have inj : ∀ I I' : σ →₀ ℕ, p ^ e • I = p ^ e • I' → I = I' := by
    intro I I' h
    ext i
    have := congrArg (fun K : σ →₀ ℕ => K i) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) this
  refine ⟨fun I => ?_, fun J hJ => ?_⟩
  · obtain ⟨r, hr⟩ := gen (p ^ e • I)
    refine ⟨r, ?_⟩
    have hmem : I ∈ Finset.Iic (p ^ e • I) := by
      rw [Finset.mem_Iic]
      intro i
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hq)
    rw [hr, Finset.sum_eq_single_of_mem I hmem, if_pos rfl]
    intro b _ hb
    rw [if_neg]
    intro h'
    exact hb (inj _ _ h')
  · obtain ⟨r, hr⟩ := gen J
    refine ⟨r, ?_⟩
    rw [hr, Finset.sum_eq_zero (fun I _ => if_neg (hJ I)), zero_add]

end PowerSeriesFrobeniusModP

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
