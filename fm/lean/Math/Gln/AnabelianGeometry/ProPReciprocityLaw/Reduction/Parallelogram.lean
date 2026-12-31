import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Flat
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Addition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Family Filter Topology

theorem nonneg_of_two_mul_le {f : ℕ → ℝ} (hf : (Set.range f).Finite) (h : ∀ k, f (2 * k) ≤ 4 * f k)
    (k : ℕ) : 0 ≤ f k := by
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Set.exists_min_image _ id hf (Set.range_nonempty f)
  simp only [Set.forall_mem_range, id] at hj
  linarith [hj k, hj (2 * j), h j]

theorem finite_range_nsmul_of_periodic {d : ℕ} {μ : (Fin d → ℚ) → ℝ}
    (h : ∀ x (n : Fin d → ℤ), μ (x + Int.cast ∘ n) = μ x) (x : Fin d → ℚ) :
    (Set.range fun k : ℕ => μ (k • x)).Finite := by
  obtain ⟨N, hN, n, hn⟩ := exists_nsmul_eq_intCast x
  have per : Function.Periodic (fun k : ℕ => μ (k • x)) N := fun k => by simp only [add_smul, hn, h]
  refine ((Set.finite_Iio N).image fun k : ℕ => μ (k • x)).subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k % N, Nat.mod_lt _ (by omega), per.map_mod_nat k⟩

variable {p g : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {Ω : Matrix (Fin g) (Fin g) ℂ}

def halfMax (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) : ℝ := sSup (halfNorms ι Ω x)

theorem tropicalTheta_eq_log_sub (x : Fin (g + g) → ℚ) :
    tropicalTheta ι Ω x = Real.log (halfMax ι Ω 0) - Real.log (halfMax ι Ω x) := rfl

theorem halfNorms_eq_range (x : Fin (g + g) → ℚ) : halfNorms ι Ω x =
    Set.range fun n : Fin (g + g) → ℤ => thetaNorm ι Ω ((2⁻¹ : ℚ) • (x + Int.cast ∘ n)) := by
  simp [halfNorms, thetaNorm, div_eq_inv_mul, mul_add]

theorem halfMax_add_intCast (x : Fin (g + g) → ℚ) (n : Fin (g + g) → ℤ) :
    halfMax ι Ω (x + Int.cast ∘ n) = halfMax ι Ω x := by
  refine congrArg sSup (.trans ?_ ((Equiv.addLeft n).surjective.range_comp _))
  simp [halfNorms, Function.comp_def, add_assoc]

theorem halfMax_nonneg (x : Fin (g + g) → ℚ) : 0 ≤ halfMax ι Ω x :=
  Real.sSup_nonneg (Set.forall_mem_range.2 fun _ => norm_nonneg _)

theorem isGreatest_halfMax (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) :
    IsGreatest (halfNorms ι Ω x) (halfMax ι Ω x) := by
  have : (halfNorms ι Ω x).Finite := by
    rw [halfNorms_eq_range]
    refine (Set.finite_range fun ε : Fin (g + g) → Fin 2 =>
      thetaNorm ι Ω fun i => (x i + (ε i : ℕ)) / 2).subset (Set.range_subset_iff.2 fun n => ?_)
    obtain ⟨k, ε, h⟩ := Addition.exists_eq_two_mul_add n
    exact ⟨ε, (thetaNorm_add_intCast ι Ω _ k).symm.trans (congrArg _ (by ext; simp [h]; ring))⟩
  exact ⟨(Set.range_nonempty _).csSup_mem this, fun _ => le_csSup this.bddAbove⟩

theorem exists_thetaNorm_eq_halfMax (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) :
    ∃ n : Fin (g + g) → ℤ, thetaNorm ι Ω ((2⁻¹ : ℚ) • (x + Int.cast ∘ n)) = halfMax ι Ω x :=
  (halfNorms_eq_range ι x ▸ isGreatest_halfMax ι Ω x).1

theorem thetaNorm_le_halfMax (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) (n : Fin (g + g) → ℤ) :
    thetaNorm ι Ω ((2⁻¹ : ℚ) • (x + Int.cast ∘ n)) ≤ halfMax ι Ω x :=
  (halfNorms_eq_range ι x ▸ isGreatest_halfMax ι Ω x).2 ⟨n, rfl⟩

theorem halfMax_parallelogram (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) (x y : Fin (g + g) → ℚ) :
    letI M := halfMax ι Ω
    M x ^ 2 * M y ^ 2 ≤ M 0 ^ 2 * (M (x + y) * M (x - y)) ∧
      ∃ n : Fin (g + g) → ℤ, M 0 ^ 2 * (M (x + y) * M (x - y)) ≤
        M (x + (2⁻¹ : ℚ) • (Int.cast ∘ n)) ^ 2 * M (y + (2⁻¹ : ℚ) • (Int.cast ∘ n)) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_isGreatest_thetaNorm_mul ι hp hΩ
  have le (x y) : N x * N y ≤ halfMax ι Ω (x + y) * halfMax ι Ω (x - y) := by
    obtain ⟨n, hn⟩ := (hN ((2⁻¹ : ℚ) • (x + y)) ((2⁻¹ : ℚ) • (x - y))).1
    refine le_of_eq_of_le ?_ (mul_le_mul (thetaNorm_le_halfMax ι Ω _ n)
      (thetaNorm_le_halfMax ι Ω _ n) (thetaNorm_nonneg ..) (halfMax_nonneg ..))
    convert hn.symm using 2 <;> congr 1 <;> module
  have ge (u v) : thetaNorm ι Ω u * thetaNorm ι Ω v ≤ N (u + v) * N (u - v) :=
    (hN u v).2 ⟨0, by simp⟩
  have square (x) : halfMax ι Ω x ^ 2 = N x * N 0 := by
    obtain ⟨n, hn⟩ := exists_thetaNorm_eq_halfMax ι Ω x
    have := (hN ((2⁻¹ : ℚ) • x) ((2⁻¹ : ℚ) • x)).2 ⟨n, rfl⟩
    rw [sub_self, show (2⁻¹ : ℚ) • x + (2⁻¹ : ℚ) • x = x by module] at this
    exact le_antisymm (by simpa only [← smul_add, hn, sq] using this) (by simpa [sq] using le x 0)
  have prod (x y) : halfMax ι Ω x ^ 2 * halfMax ι Ω y ^ 2 = halfMax ι Ω 0 ^ 2 * (N x * N y) := by
    simp only [square]
    ring
  obtain ⟨m, hm⟩ := exists_thetaNorm_eq_halfMax ι Ω (x + y)
  obtain ⟨n, hn⟩ := exists_thetaNorm_eq_halfMax ι Ω (x - y)
  refine ⟨by grw [prod x y, le], m - n, ?_⟩
  rw [← hm, ← hn, ← halfMax_add_intCast ι (x + _) n, prod]
  refine mul_le_mul_of_nonneg_left ((ge _ _).trans_eq ?_) (sq_nonneg _)
  congr 2 <;> ext <;> simp <;> ring

theorem halfMax_pos (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) (x : Fin (g + g) → ℚ) :
    0 < halfMax ι Ω x := by
  refine (halfMax_nonneg ι x).lt_of_ne' fun hx => ?_
  have spread (k : ℕ) (n : Fin (g + g) → ℤ) : halfMax ι Ω ((2⁻¹ : ℚ) ^ k • (x + Int.cast ∘ n)) = 0 := by
    induction k with
    | zero => rwa [pow_zero, one_smul, halfMax_add_intCast]
    | succ k ih =>
      generalize hy : (2⁻¹ : ℚ) ^ (k + 1) • (x + Int.cast ∘ n) = y
      have := (halfMax_parallelogram ι hp hΩ y y).1
      rw [show y + y = (2⁻¹ : ℚ) ^ k • (x + Int.cast ∘ n) by rw [← hy]; module, ih, zero_mul,
        mul_zero] at this
      simpa using this.antisymm (mul_self_nonneg _)
  have zero (k : ℕ) (n : Fin (g + g) → ℤ) : theta Ω (fun i => 2⁻¹ ^ k * (x i + n i) / 2) = 0 := by
    have := (isGreatest_halfMax ι Ω ((2⁻¹ : ℚ) ^ k • (x + Int.cast ∘ n))).2 ⟨0, rfl⟩
    rw [spread] at this
    simpa [mul_add] using this
  obtain ⟨z, hz⟩ := exists_theta_ne_zero hΩ
  suffices Tendsto (fun (k : ℕ) i => (2⁻¹ ^ k * (x i + ⌈2 ^ k * 2 * z i - x i⌉) / 2 : ℝ)) atTop (𝓝 z) by
    have := ((continuous_theta hΩ).tendsto z).comp this
    simp only [Function.comp_def, zero, tendsto_const_nhds_iff] at this
    exact hz this.symm
  refine tendsto_pi_nhds.2 fun i => ?_
  have one (k : ℕ) : (2⁻¹ : ℝ) ^ k * 2 ^ k = 1 := by simp
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero (g := fun k => 2⁻¹ ^ k / 2) (fun k => ?_)
    (fun k => ?_) ?_)
  · linear_combination (2⁻¹ : ℝ) ^ k / 2 * Int.le_ceil (2 ^ k * 2 * z i - x i) - z i * one k
  · linear_combination (2⁻¹ : ℝ) ^ k / 2 * (Int.ceil_lt_add_one (2 ^ k * 2 * z i - x i)).le +
      z i * one k
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).div_const 2

theorem isFlat_tropicalTheta (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) : IsFlat (tropicalTheta ι Ω) := by
  obtain ⟨L, hL⟩ : ∃ L : _ → ℝ, ∀ x, halfMax ι Ω x = Real.exp (L x) :=
    ⟨_, fun x => (Real.exp_log (halfMax_pos ι hp hΩ x)).symm⟩
  have H := halfMax_parallelogram ι hp hΩ
  simp only [hL, sq, ← Real.exp_add, Real.exp_le_exp] at H
  have eq (x) : tropicalTheta ι Ω x = L 0 - L x := by simp [tropicalTheta_eq_log_sub, hL]
  have per (x n) : tropicalTheta ι Ω (x + Int.cast ∘ n) = tropicalTheta ι Ω x := by
    simp only [tropicalTheta_eq_log_sub, halfMax_add_intCast]
  generalize tropicalTheta ι Ω = μ at *
  have le (x y) : μ (x + y) + μ (x - y) ≤ 2 * (μ x + μ y) := by
    simp only [eq]
    linarith [(H x y).1]
  refine ⟨fun x => ?_, by simp [eq], per, le, fun x y => (H x y).2.imp fun n hn => le_antisymm ?_ ?_⟩
  · refine (nonneg_of_two_mul_le (finite_range_nsmul_of_periodic per x) (fun k => ?_) 1).trans_eq
      (by simp)
    have := le (k • x) (k • x)
    rw [sub_self, eq 0, ← add_smul, ← two_mul k] at this
    linarith
  · refine le_of_eq_of_le ?_ (le _ _)
    rw [← per (x + y) n]
    congr 2 <;> module
  · simp only [eq]
    linarith

theorem halfMax_eq_mul_exp (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) (x : Fin (g + g) → ℚ) :
    halfMax ι Ω x = halfMax ι Ω 0 * Real.exp (-tropicalTheta ι Ω x) := by
  have := halfMax_pos ι hp hΩ
  rw [tropicalTheta_eq_log_sub, neg_sub, Real.exp_sub, Real.exp_log (this _), Real.exp_log (this _),
    mul_div_cancel₀ _ (this _).ne']

theorem parallelogram : Parallelogram := fun _ _ _ ι Ω hp hΩ =>
  ⟨isFlat_tropicalTheta ι hp hΩ, _, halfMax_pos ι hp hΩ 0, fun x =>
    halfMax_eq_mul_exp ι hp hΩ x ▸ isGreatest_halfMax ι Ω x⟩

end MainClauses.AnabelianReciprocity.ProP.Reduction
