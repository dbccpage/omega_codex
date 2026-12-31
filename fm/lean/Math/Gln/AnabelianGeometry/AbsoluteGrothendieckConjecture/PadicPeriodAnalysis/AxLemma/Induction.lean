import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.AlgebraicallyClosedCase

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma

open Polynomial

universe u v

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
  [CharZero F] {L : Type v} [Field L] [Algebra F L] [IsAlgClosed L] [Algebra.IsAlgebraic F L]

theorem ax_exists_spectralNorm_sub_algebraMap_le_of_conj_le {p : ℕ} (hp : p.Prime) (hpF : ‖(p : F)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    ∀ x : L, (minpoly F x).natDegree = n → ∀ ε : ℝ,
      (∀ τ : L ≃ₐ[F] L, spectralNorm F L (τ x - x) ≤ ε) →
      ∃ y : F, spectralNorm F L (x - algebraMap F L y) ≤ (p : ℝ) ^ (axExponent p n) * ε := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hxn ε hε
  have hε0 : 0 ≤ ε := by simpa [spectralNorm_zero] using hε AlgEquiv.refl
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpD : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hC1 : ∀ m, 1 ≤ (p : ℝ) ^ axExponent p m :=
    fun m => Real.one_le_rpow hp1 (axExponent_nonneg hp.one_lt m)
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hpos := minpoly.natDegree_pos hint
  by_cases h1 : n = 1
  · rw [h1] at hxn
    obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 hxn
    refine ⟨y, ?_⟩
    rw [hy, sub_self, spectralNorm_zero]
    exact mul_nonneg (Real.rpow_nonneg hpD.le _) hε0
  have hn2 : 2 ≤ n := by omega
  obtain ⟨q, hq1, hqn, hcase⟩ := exists_norm_choose_eq_one_or_prime_pow (F := F) hp hpF hn2
  obtain ⟨z, hz, hzb⟩ := ax_exists_root_hasseDeriv_minpoly (F := F) x (q := q) (by omega) hε
  rw [hxn] at hzb
  have hhdeg : (hasseDeriv q (minpoly F x)).natDegree = n - q := by
    rw [natDegree_hasseDeriv, hxn]
  have hh0 : hasseDeriv q (minpoly F x) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hhdeg; omega
  have hdz : (minpoly F z).natDegree ≤ n - q :=
    hhdeg ▸ natDegree_le_of_dvd (minpoly.dvd F z hz) hh0
  have hτz : ∀ τ : L ≃ₐ[F] L,
      spectralNorm F L (τ z - z) ≤ max (spectralNorm F L (x - z)) ε := by
    intro τ
    have e : τ z - z = τ (z - x) + ((τ x - x) + (x - z)) := by rw [map_sub]; ring
    rw [e]
    have h1 : spectralNorm F L (τ (z - x)) = spectralNorm F L (x - z) := by
      rw [← spectralNorm_eq_of_equiv, axLemma_spectralNorm_sub_comm]
    refine (axLemma_spectralNorm_add_le_max _ _).trans (max_le ?_ ((axLemma_spectralNorm_add_le_max _ _).trans (max_le ?_ ?_)))
    · rw [h1]; exact le_max_left _ _
    · exact (hε τ).trans (le_max_right _ _)
    · exact le_max_left _ _
  obtain ⟨y, hy⟩ := ih (minpoly F z).natDegree (by omega) z rfl _ hτz
  refine ⟨y, ?_⟩
  set d := (minpoly F z).natDegree with hd
  set εz := max (spectralNorm F L (x - z)) ε with hεz
  have hxy : spectralNorm F L (x - algebraMap F L y) ≤ (p : ℝ) ^ axExponent p d * εz := by
    have e : x - algebraMap F L y = (x - z) + (z - algebraMap F L y) := by ring
    rw [e]
    refine (axLemma_spectralNorm_add_le_max _ _).trans (max_le ?_ hy)
    calc spectralNorm F L (x - z) ≤ εz := le_max_left _ _
      _ = 1 * εz := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC1 d) (le_max_of_le_right hε0)
  refine hxy.trans ?_
  rcases hcase with hc | ⟨k, hnk, hqk, hc⟩
  · rw [hc, one_mul] at hzb
    have hxz : spectralNorm F L (x - z) ≤ ε :=
      (pow_le_pow_iff_left₀ (spectralNorm_nonneg _) hε0 (by omega : n - q ≠ 0)).1 hzb
    have : εz = ε := max_eq_right hxz
    rw [this]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hp1 (axExponent_mono hp.one_lt (by omega))) hε0
  · rw [hc] at hzb
    have hD0 : n - q ≠ 0 := by omega
    have hcD : ((p : ℝ) ^ (((n - q : ℕ) : ℝ)⁻¹)) ^ (n - q) = p :=
      Real.rpow_inv_natCast_pow hpD.le hD0
    have hc1 : 1 ≤ (p : ℝ) ^ (((n - q : ℕ) : ℝ)⁻¹) := Real.one_le_rpow hp1 (by positivity)
    have hxz : spectralNorm F L (x - z) ≤ (p : ℝ) ^ (((n - q : ℕ) : ℝ)⁻¹) * ε := by
      apply (pow_le_pow_iff_left₀ (spectralNorm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hpD.le _) hε0) hD0).1
      rw [mul_pow, hcD]
      have := mul_le_mul_of_nonneg_left hzb hpD.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpD.ne', one_mul] at this
    have hεz' : εz ≤ (p : ℝ) ^ (((n - q : ℕ) : ℝ)⁻¹) * ε :=
      max_le hxz (le_mul_of_one_le_left hε0 hc1)
    have hstep := axExponent_step (p := p) hp.two_le k d (by rw [← hnk, ← hqk]; exact hdz)
    calc (p : ℝ) ^ axExponent p d * εz
        ≤ (p : ℝ) ^ axExponent p d * ((p : ℝ) ^ (((n - q : ℕ) : ℝ)⁻¹) * ε) :=
          mul_le_mul_of_nonneg_left hεz' (Real.rpow_nonneg hpD.le _)
      _ = (p : ℝ) ^ (axExponent p d + ((n - q : ℕ) : ℝ)⁻¹) * ε := by
          rw [Real.rpow_add hpD]; ring
      _ ≤ (p : ℝ) ^ axExponent p n * ε := by
        apply mul_le_mul_of_nonneg_right _ hε0
        apply Real.rpow_le_rpow_of_exponent_le hp1
        rw [hnk, hqk, ← one_div]
        linarith [hstep]

end AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma
