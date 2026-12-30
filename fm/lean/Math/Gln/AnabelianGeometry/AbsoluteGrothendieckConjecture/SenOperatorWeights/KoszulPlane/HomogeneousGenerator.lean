import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.HomogeneousComponents

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {m : ℕ} {w : Fin (m + 1) → ℤ}

def expPartialSum (y : PS m CC) (N : ℕ) : PS m CC := ∑ k ∈ Finset.range N, C ((k.factorial : CC)⁻¹) * y ^ k

theorem euler_expPartialSum_succ (y : PS m CC) (N : ℕ) : WeightedEulerOperator w (expPartialSum y (N + 1)) = WeightedEulerOperator w y * expPartialSum y N := by
  induction N with
  | zero => simp [expPartialSum, seriesEuler_one]
  | succ n ih =>
    have e1 : expPartialSum y (n + 1 + 1) = expPartialSum y (n + 1) + C (((n + 1).factorial : CC)⁻¹) * y ^ (n + 1) :=
      Finset.sum_range_succ _ _
    have e2 : expPartialSum y (n + 1) = expPartialSum y n + C ((n.factorial : CC)⁻¹) * y ^ n := Finset.sum_range_succ _ _
    have e3 : (C (((n + 1).factorial : CC)⁻¹) : PS m CC) * ((n + 1 : ℕ) : PS m CC) = C ((n.factorial : CC)⁻¹) := by
      rw [← map_natCast (C : CC →+* PS m CC), ← map_mul, Nat.factorial_succ]
      congr 1
      have : ((n + 1 : ℕ) : CC) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have : ((n.factorial : ℕ) : CC) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      rw [Nat.cast_mul]
      field_simp
    rw [e1, seriesEuler_add, ih, seriesEuler_C_mul, seriesEuler_pow_succ, e2]
    linear_combination (y ^ n * WeightedEulerOperator w y) * e3

theorem coeff_expPartialSum_stable {y : PS m CC} (hy : constantCoeff y = 0) (I : Fin (m + 1) →₀ ℕ) (N : ℕ)
    (hN : Finsupp.degree I + 1 ≤ N) : coeff I (expPartialSum y N) = coeff I (expPartialSum y (Finsupp.degree I + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have e2 : expPartialSum y (n + 1) = expPartialSum y n + C ((n.factorial : CC)⁻¹) * y ^ n := Finset.sum_range_succ _ _
    have h0 : coeff I (y ^ n) = 0 := coeff_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast hn) (le_order_pow_of_constantCoeff_eq_zero n hy))
    rw [e2, map_add, ih, coeff_C_mul, h0, mul_zero, add_zero]

theorem k2_exp {y : PS m CC} (hy : constantCoeff y = 0) :
    ∃ g : PS m CC, constantCoeff g = 1 ∧ WeightedEulerOperator w g = WeightedEulerOperator w y * g := by
  classical
  let g : PS m CC := fun I => coeff I (expPartialSum y (Finsupp.degree I + 1))
  have hg : ∀ I, coeff I g = coeff I (expPartialSum y (Finsupp.degree I + 1)) := fun _ => rfl
  refine ⟨g, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hg]
    simp [expPartialSum]
  · ext I
    rw [coeff_euler_eq_weight_mul, hg, ← coeff_expPartialSum_stable hy I (Finsupp.degree I + 1 + 1) (by omega), ← coeff_euler_eq_weight_mul, euler_expPartialSum_succ,
      coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hg, coeff_expPartialSum_stable hy x.2 _ (by rw [← hx, map_add]; omega)]

theorem k2_homog {ι : Type} (c : ι → PS m CC) (wa : ι → ℤ) (u : PS m CC) (hu : constantCoeff u = 1)
    (h : ∀ a, WeightedEulerOperator w (c a) + (wa a : PS m CC) * c a = u * c a) :
    ∃ g : PS m CC, constantCoeff g = 1 ∧ ∀ a, isWeightHomogeneous w (g * c a) (1 - wa a) := by
  let y : PS m CC := fun I => -((k2_wt w I : CC)⁻¹ * coeff I u)
  have hy : ∀ I, coeff I y = -((k2_wt w I : CC)⁻¹ * coeff I u) := fun _ => rfl
  have hy0 : constantCoeff y = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hy, k2_wt_zero]; simp
  have hE : WeightedEulerOperator w y = k2_pi w 0 u - u := by
    ext I
    rw [coeff_euler_eq_weight_mul, hy, map_sub, k2_coeff_pi]
    split_ifs with hI
    · rw [hI]; simp
    · have : (k2_wt w I : CC) ≠ 0 := by exact_mod_cast hI
      field_simp
      ring
  obtain ⟨g, hg, hE2⟩ := k2_exp (w := w) hy0
  refine ⟨g, hg, fun a => ?_⟩
  have h1 : WeightedEulerOperator w (g * c a) + (wa a : PS m CC) * (g * c a) = (g * c a) * k2_pi w 0 u := by
    rw [seriesEuler_mul, hE2, hE]
    linear_combination g * h a
  rw [isWeightHomogeneous_iff_coeff]
  intro I hI
  by_contra hne
  set k := k2_wt w I with hk
  have h2 := congrArg (k2_pi w k) h1
  have h3 := k2_pi_mul (w := w) (isWeightHomogeneous_weightComponent (w := w) 0 u) k (g * c a)
  have h4 := k2_pi_mul (w := w) (x := (wa a : PS m CC)) (q := 0) (by
    rw [isWeightHomogeneous, show ((wa a : ℤ) : PS m CC) = C (wa a : CC) by simp, seriesEuler_C]; simp) k (g * c a)
  rw [add_zero] at h3 h4
  rw [k2_pi_add, weightComponent_euler, h3, mul_comm (wa a : PS m CC), h4] at h2
  have h5 : k2_pi w k (g * c a) ≠ 0 := fun h0 => hne (by
    have := congrArg (coeff I) h0
    rwa [k2_coeff_pi, if_pos rfl, map_zero] at this)
  have h6 : (k : PS m CC) + (wa a : PS m CC) = k2_pi w 0 u :=
    mul_left_cancel₀ h5 (by linear_combination h2)
  have h7 := congrArg constantCoeff h6
  rw [← coeff_zero_eq_constantCoeff_apply (k2_pi w 0 u), k2_coeff_pi, if_pos k2_wt_zero,
    coeff_zero_eq_constantCoeff_apply, hu, map_add, map_intCast, map_intCast] at h7
  have h8 : k + wa a = 1 := by exact_mod_cast h7
  exact hI (by omega)

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
