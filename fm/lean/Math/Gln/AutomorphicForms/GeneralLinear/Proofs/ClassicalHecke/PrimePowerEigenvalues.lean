import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

theorem hZ0 (b : Multiset ℂ) : SphericalZetaIntegral.hZ b 0 = 1 := by
  unfold SphericalZetaIntegral.hZ
  rw [if_pos le_rfl, Int.toNat_zero, EigenvectorFromZeros.hs]

theorem mul {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → Multiset ℂ) (m m' : ℕ) (h : m.Coprime m') :
    muT χ b (m * m') = muT χ b m * muT χ b m' := by
  unfold muT
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors, Nat.cast_mul, map_mul,
    Finset.prod_congr rfl fun p hp => by rw [Nat.factorization_eq_of_coprime_left h (Nat.mem_primeFactors_iff_mem_primeFactorsList.1 hp)],
    Finset.prod_congr (s₁ := m'.primeFactors) rfl fun p hp => by rw [Nat.factorization_eq_of_coprime_right h (Nat.mem_primeFactors_iff_mem_primeFactorsList.1 hp)]]
  ring

theorem ppow {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → Multiset ℂ) (p k : ℕ) (hp : p.Prime) :
    muT χ b (p ^ k) = χ p ^ k * SphericalZetaIntegral.hZ (b p) k := by
  unfold muT
  rw [Nat.cast_pow, map_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hZ0]
  · rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

theorem main : CompleteHomogeneousGeneratingSeries → HeckeSeriesCoefficientBound → HeckeMultiplierMultiplicativeBound := by
  intro hser ⟨_, _, hbd, hdn⟩ N χ b
  refine ⟨mul χ b, ppow χ b, fun n m δ hm hc hb => ?_⟩
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm
  | one =>
    have : muT χ b 1 = 1 := by simpa [hZ0] using ppow χ b 2 0 Nat.prime_two
    rw [this, (hdn n).1]; simp
  | prime_pow p k hp hk =>
    have hpN : ¬ p ∣ N := fun hd => by
      have h1 : p ∣ Nat.gcd (p ^ k) N := Nat.dvd_gcd (dvd_pow_self p hk.ne') hd
      rw [hc] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
    obtain ⟨hcard, hz⟩ := hb p hp hpN
    have h0 : (0 : ℝ) ≤ (p : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg p) δ
    have h2 := hbd p k ((p : ℝ) ^ δ) _ (b p) hp h0 (hser (b p)) hz
    rw [hcard] at h2
    rw [ppow χ b p k hp, norm_mul, norm_pow]
    have h3 : ‖χ (p : ZMod N)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    have h4 : (((p ^ k : ℕ) : ℝ)) ^ δ = ((p : ℝ) ^ δ) ^ k := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
    rw [h4]
    calc _ ≤ 1 * ‖SphericalZetaIntegral.hZ (b p) k‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  | coprime a c ha hc' hac iha ihc =>
    have h1 := iha (by omega) (Nat.Coprime.coprime_mul_right hc)
    have h2 := ihc (by omega) (Nat.Coprime.coprime_mul_left hc)
    rw [mul χ b a c hac, norm_mul, (hdn n).2 a c hac, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg c)]
    calc _ ≤ (dn n a * (a : ℝ) ^ δ) * (dn n c * (c : ℝ) ^ δ) := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.PrimePowerEigenvalues
