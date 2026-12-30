import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimeOrderCharacters.GeometricSumBounds

open Finset

namespace GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli

theorem exists_primes_one_mod_log_prod_le (p : ℕ) (hp : p.Prime) : ∃ C : ℝ, ∀ n : ℕ, ∃ P : Finset ℕ, P.card = n ∧
    (∀ ℓ ∈ P, ℓ.Prime ∧ ℓ % p = 1) ∧ Real.log (∏ ℓ ∈ P, ℓ : ℕ) ≤ C * (n + 1) ^ 3 := by
  refine ⟨4 * p ^ 3, fun n => ?_⟩
  set a := p * (p * n).factorial with ha
  have ha0 : 0 < a := Nat.mul_pos hp.pos (Nat.factorial_pos _)
  set f : ℕ → ℕ := fun ν => Nat.minFac (∑ i ∈ range p, (a * ν) ^ i) with hf
  set s := Finset.Icc 1 (p * n) with hs
  have hfd : ∀ ν, f ν ∣ ∑ i ∈ range p, (a * ν) ^ i := fun ν => Nat.minFac_dvd _
  have hge : ∀ ν ∈ s, 2 ≤ ∑ i ∈ range p, (a * ν) ^ i := fun ν hν => by
    rw [hs, Finset.mem_Icc] at hν
    exact phi_ge p (a * ν) hp.two_le (Nat.mul_pos ha0 (by omega))
  have hfp : ∀ ν ∈ s, (f ν).Prime := fun ν hν => by
    apply Nat.minFac_prime
    have := hge ν hν
    omega
  have hfa : ∀ ν ∈ s, ¬ f ν ∣ a := fun ν hν h =>
    not_dvd_y (hfp ν hν) hp.ne_zero (hfd ν) (dvd_mul_of_dvd_left h ν)
  have hfbig : ∀ ν ∈ s, p * n < f ν := fun ν hν => by
    by_contra h
    push Not at h
    exact hfa ν hν (dvd_mul_of_dvd_right (Nat.dvd_factorial (hfp ν hν).pos h) p)
  have hfm : ∀ ν ∈ s, f ν % p = 1 := fun ν hν =>
    modp hp (hfp ν hν) (hfd ν) (dvd_mul_of_dvd_left (dvd_mul_right p _) ν)
  have exists_place_above₆ : ∀ b ∈ s.image f, #{x ∈ s | f x = b} ≤ p := by
    intro b hb
    obtain ⟨ν0, hν0, rfl⟩ := Finset.mem_image.mp hb
    apply fiber hp.ne_zero (hfp ν0 hν0) (hfa ν0 hν0)
    intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨?_, hx.2 ▸ hfd x⟩
    have h1 := hfbig x hx.1
    rw [hx.2] at h1
    have h2 := hx.1
    rw [hs, Finset.mem_Icc] at h2
    omega
  have hcard := Finset.card_le_mul_card_image s p exists_place_above₆
  have hs2 : #s = p * n := by rw [hs, Nat.card_Icc]; omega
  rw [hs2] at hcard
  have hn : n ≤ #(s.image f) := Nat.le_of_mul_le_mul_left hcard hp.pos
  obtain ⟨P, hPs, hPn⟩ := Finset.exists_subset_card_eq (s := s.image f) (n := n) hn
  have hPp : ∀ ℓ ∈ P, ℓ.Prime ∧ ℓ % p = 1 := fun ℓ hℓ => by
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (hPs hℓ)
    exact ⟨hfp ν hν, hfm ν hν⟩
  refine ⟨P, hPn, hPp, ?_⟩
  set M := p * (n + 1) with hM
  have hM1 : 1 ≤ M := Nat.mul_pos hp.pos (Nat.succ_pos n)
  have hpM : p ≤ M := Nat.le_mul_of_pos_right p (Nat.succ_pos n)
  have hnM : p * n ≤ M := Nat.mul_le_mul_left p (Nat.le_succ n)
  have hfac : (p * n).factorial ≤ M ^ M :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hnM _).trans (Nat.pow_le_pow_right hM1 hnM))
  have hle : ∀ ℓ ∈ P, ℓ ≤ M ^ (p * (M + 2) + 1) := fun ℓ hℓ => by
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (hPs hℓ)
    have hg := hge ν hν
    rw [hs, Finset.mem_Icc] at hν
    have hy1 : 1 ≤ a * ν := Nat.mul_pos ha0 (by omega)
    have hνM : ν ≤ M := hν.2.trans hnM
    have hy : a * ν ≤ M ^ (M + 2) := by
      calc a * ν = p * (p * n).factorial * ν := rfl
        _ ≤ M * M ^ M * M := by gcongr
        _ = M ^ (M + 2) := by ring
    calc f ν ≤ ∑ i ∈ range p, (a * ν) ^ i := Nat.minFac_le (by omega)
      _ ≤ p * (a * ν) ^ p := phi_le p _ hy1
      _ ≤ M * (M ^ (M + 2)) ^ p := by gcongr
      _ = M ^ (p * (M + 2) + 1) := by ring
  set E := p * (M + 2) + 1 with hE
  have hprod : ∏ ℓ ∈ P, ℓ ≤ (M ^ E) ^ n :=
    (Finset.prod_le_pow_card P _ _ hle).trans_eq (by rw [hPn])
  have hpos : 0 < ∏ ℓ ∈ P, ℓ := Finset.prod_pos fun ℓ hℓ => (hPp ℓ hℓ).1.pos
  have hnat : n * E * M ≤ 4 * p ^ 3 * (n + 1) ^ 3 := by
    have hp2 := hp.two_le
    have hE4 : E ≤ 4 * p ^ 2 * (n + 1) := by
      rw [hE, hM]
      nlinarith
    calc n * E * M ≤ (n + 1) * (4 * p ^ 2 * (n + 1)) * (p * (n + 1)) := by
          rw [hM]; gcongr; omega
      _ = 4 * p ^ 3 * (n + 1) ^ 3 := by ring
  have hlM : Real.log M ≤ M := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hM1 : (0 : ℝ) < M)
    linarith
  have hlM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
  calc Real.log ((∏ ℓ ∈ P, ℓ : ℕ) : ℝ) ≤ Real.log (((M ^ E) ^ n : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hprod)
    _ = n * (E * Real.log M) := by
        push_cast
        rw [Real.log_pow, Real.log_pow]
    _ ≤ n * (E * M) := by gcongr
    _ = ((n * E * M : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((4 * p ^ 3 * (n + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 4 * p ^ 3 * ((n : ℝ) + 1) ^ 3 := by push_cast; ring

end GeneralLinearForms.Proofs₂.PrimeOrderPrimeModuli
