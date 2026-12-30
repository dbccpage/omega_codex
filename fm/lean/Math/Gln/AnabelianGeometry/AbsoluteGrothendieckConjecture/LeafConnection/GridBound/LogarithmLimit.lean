import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.ExponentialSumRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Monomials

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m : ℕ} {r : Fin (m + 1) → ℝ}

def r2_lin (y : Fin (m + 1) → CC) : PS m CC := ∑ i, C (y i) * X i

theorem r2_coeff_lin (y : Fin (m + 1) → CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (r2_lin y) = if I.degree = 1 then coeff I (ex y) else 0 := by
  classical
  unfold r2_lin
  simp only [map_sum, coeff_C_mul, coeff_X]
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, I = Finsupp.single j 1 := by
      obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff I).1 (by simpa [Finsupp.degree_apply, Finsupp.sum] using h)
      exact ⟨j, hj⟩
    rw [Finset.sum_eq_single j, coeff_expSeries, Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [Finsupp.single_apply, hb.symm]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h2
      exact hb ((Finsupp.single_left_inj one_ne_zero).1 h2).symm
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg, mul_zero]
    rintro rfl
    exact h (by simp)

theorem r2_coeff_ex_smul (c : CC) (y : Fin (m + 1) → CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (ex (c • y)) = c ^ I.degree * coeff I (ex y) := by
  rw [coeff_expSeries, coeff_expSeries, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [mul_pow, mul_div_assoc]

theorem r2_Le_of_le (hr : ∀ i, 0 ≤ r i) {f g : PS m CC} {K L : ℝ} (hL : 0 ≤ L) (hg : HasGaussNormLe r g K)
    (h : ∀ I, ‖coeff I f‖ ≤ L * ‖coeff I g‖) : HasGaussNormLe r f (L * K) := by
  have key : ∀ I : Fin (m + 1) →₀ ℕ, ‖coeff I f‖ * ∏ i, r i ^ I i ≤ L * (‖coeff I g‖ * ∏ i, r i ^ I i) := fun I => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h I) (prod_pow_multiIndex_nonneg hr I)
  refine ⟨?_, fun I => (key I).trans (mul_le_mul_of_nonneg_left (hg.2 I) hL)⟩
  have h1 := hg.1
  unfold IsRestricted at h1 ⊢
  simp only [finsupp_prod_pow_eq_prod] at h1 ⊢
  refine squeeze_zero (fun I => mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr I)) key ?_
  simpa using h1.const_mul L

theorem r2_log1 (hr : ∀ i, 0 ≤ r i) {y : Fin (m + 1) → CC} (hy : HasGaussNormLe r (ex y) 1) {c : CC} (hc : c ≠ 0)
    (hc1 : ‖c‖ ≤ 1) : HasGaussNormLe r (C c⁻¹ * (ex (c • y) - 1) - r2_lin y) ‖c‖ := by
  classical
  have := r2_Le_of_le (f := C c⁻¹ * (ex (c • y) - 1) - r2_lin y) hr (norm_nonneg c) hy fun I => by
    rw [map_sub, coeff_C_mul, map_sub, r2_coeff_ex_smul, r2_coeff_lin, coeff_one]
    by_cases h0 : I = 0
    · subst h0
      have : coeff (0 : Fin (m + 1) →₀ ℕ) (ex y) = 1 := constantCoeff_expSeries₃ y
      simp [this]
    have hd : I.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff I).1 h)
    rw [if_neg h0, sub_zero]
    split_ifs with h1
    · rw [h1, pow_one, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_self, norm_zero]; positivity
    · obtain ⟨n, hn⟩ : ∃ n, I.degree = n + 2 := ⟨I.degree - 2, by omega⟩
      have e : c⁻¹ * (c ^ (n + 2) * coeff I (ex y)) = c ^ n * (c * coeff I (ex y)) := by field_simp; ring
      rw [sub_zero, hn, e, norm_mul, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hc1)
  simpa using this

theorem r2_log (hL : extendsPadicNorm CC p) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : ∀ i, 0 ≤ r i)
    (y : Fin (m + 1) → CC) {η : ℝ} (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → HasGaussNormLe r (C ((p : CC) ^ N)⁻¹ * (ex ((p : CC) ^ N • y) - 1) - r2_lin y) η := by
  have hom : 0 < expConvergenceRadius p := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le hL hr (fun _ : Unit => y) (half_pos hom)
  have hp0 : (p : CC) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_prime_lt_one₃
  have hpp : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have e1 : ((p ^ k : ℕ) • y) = (p : CC) ^ k • y := by rw [← Nat.cast_smul_eq_nsmul CC]; simp
  have hy : HasGaussNormLe r (ex ((p : CC) ^ k • y)) 1 := gaussLe_expSeries_one hL hr fun i => by
    rw [← e1]; exact (hk () i).trans_lt (half_lt_self hom)
  obtain ⟨M0, hM0⟩ := exists_pow_lt_of_lt_one (mul_pos hη (pow_pos hpp k)) hp1
  refine ⟨k + M0, fun N hN => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + k := ⟨N - k, by omega⟩
  have h1 := r2_log1 hr hy (pow_ne_zero M hp0) (by rw [norm_pow, hp]; exact pow_le_one₀ hpp.le hp1.le)
  have h2 := gaussLe_mul hr (gaussLe_C (r := r) ((p : CC) ^ k)⁻¹) h1
  have e2 : C ((p : CC) ^ (M + k))⁻¹ * (ex ((p : CC) ^ (M + k) • y) - 1) - r2_lin y =
      C ((p : CC) ^ k)⁻¹ * (C ((p : CC) ^ M)⁻¹ * (ex ((p : CC) ^ M • (p : CC) ^ k • y) - 1) -
        r2_lin ((p : CC) ^ k • y)) := by
    have : (C ((p : CC) ^ k)⁻¹ : PS m CC) * r2_lin ((p : CC) ^ k • y) = r2_lin y := by
      unfold r2_lin
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← map_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hp0), one_mul]
    rw [mul_sub (C ((p : CC) ^ k)⁻¹), this, smul_smul, ← pow_add, ← mul_assoc, ← map_mul, pow_add, mul_inv, mul_comm (((p : CC) ^ M)⁻¹)]
  rw [e2]
  refine gaussLe_mono h2 ?_
  rw [norm_inv, norm_pow, norm_pow, hp, inv_mul_le_iff₀ (pow_pos hpp k), mul_comm]
  exact (pow_le_pow_of_le_one hpp.le hp1.le (by omega)).trans hM0.le

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
