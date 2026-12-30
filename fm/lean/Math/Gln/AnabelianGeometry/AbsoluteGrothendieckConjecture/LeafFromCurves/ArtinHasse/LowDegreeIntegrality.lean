import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.LogTeichmullerExponential

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem norm_coeff_mul_le_one_of_le_degree {m : ℕ} {f g : PowerSeries K} (hf : ∀ j ≤ m, ‖coeff j f‖ ≤ 1)
    (hg : ∀ j ≤ m, ‖coeff j g‖ ≤ 1) : ∀ j ≤ m, ‖coeff j (f * g)‖ ≤ 1 := by
  intro j hj
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul]
  exact mul_le_one₀ (hf _ (by omega)) (norm_nonneg _) (hg _ (by omega))

theorem norm_coeff_prod_le_one_of_le_degree {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → PowerSeries K)
    (hf : ∀ i ∈ s, ∀ j ≤ m, ‖coeff j (f i)‖ ≤ 1) : ∀ j ≤ m, ‖coeff j (∏ i ∈ s, f i)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact norm_coeff_mul_le_one_of_le_degree (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem coeff_pow_lt {y : PowerSeries K} (hy0 : constantCoeff y = 0) {j d : ℕ} (h : j < d) :
    coeff j (y ^ d) = 0 := by
  obtain ⟨z, rfl⟩ := (X_dvd_iff).mpr hy0
  rw [mul_pow]
  exact coeff_X_pow_mul_lt _ h

theorem norm_coeff_pow_le_inv_pow_two_mul {m : ℕ} {y : PowerSeries K}
    (hy : ∀ j ≤ m, ‖coeff j y‖ ≤ ((p : ℝ)⁻¹) ^ 2) (d : ℕ) :
    ∀ j ≤ m, ‖coeff j (y ^ d)‖ ≤ ((p : ℝ)⁻¹) ^ (2 * d) := by
  have hb0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  induction d with
  | zero =>
    intro j _
    rw [pow_zero, coeff_one, mul_zero, pow_zero]
    split_ifs <;> simp
  | succ d ih =>
    intro j hj
    rw [pow_succ, coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [norm_mul, show 2 * (d + 1) = 2 * d + 2 by ring, pow_add]
    exact mul_le_mul (ih _ (by omega)) (hy _ (by omega)) (norm_nonneg _) (by positivity)

theorem norm_coeff_ex1_le_one_of_le_inv_sq [CharZero K] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {m : ℕ} {y : PowerSeries K}
    (hy0 : constantCoeff y = 0) (hy : ∀ j ≤ m, ‖coeff j y‖ ≤ ((p : ℝ)⁻¹) ^ 2) :
    ∀ j ≤ m, ‖coeff j (ex1 y)‖ ≤ 1 := by
  have hb0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hb1 : (p : ℝ)⁻¹ ≤ 1 := inv_prime_cast_lt_one.le
  intro j hj
  rw [ex1, coeff_subst' (HasSubst.of_constantCoeff_zero' hy0),
    finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
    rw [coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast, norm_mul, norm_div, norm_one,
      norm_natCast_eq_inv_pow_padicValNat₃ hp (Nat.factorial_ne_zero d)]
    have hv : padicValNat p d.factorial ≤ 2 * d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have := padicValNat_factorial_lt_of_ne_zero p hd.ne'
        omega
    have h1 := norm_coeff_pow_le_inv_pow_two_mul hy d j hj
    have h2 : ((p : ℝ)⁻¹) ^ (2 * d) ≤ ((p : ℝ)⁻¹) ^ padicValNat p d.factorial :=
      pow_le_pow_of_le_one hb0.le hb1 hv
    rw [one_div_mul_eq_div, div_le_one (pow_pos hb0 _)]
    exact h1.trans h2
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hd (by rw [coeff_pow_lt hy0 (by omega), smul_zero])

end

end AbsoluteGrothendieck.TiltCurvesLeaf
