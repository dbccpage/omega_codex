import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {w : Fin (m + 1) → ℤ}

def k2_wt (w : Fin (m + 1) → ℤ) (I : Fin (m + 1) →₀ ℕ) : ℤ := ∑ i, w i * (I i : ℤ)
def isWeightHomogeneous (w : Fin (m + 1) → ℤ) (f : PS m CC) (k : ℤ) : Prop := WeightedEulerOperator w f = (k : PS m CC) * f
def k2_pi (w : Fin (m + 1) → ℤ) (k : ℤ) (f : PS m CC) : PS m CC :=
  fun I => if k2_wt w I = k then coeff I f else 0

theorem k2_wt_add (I J : Fin (m + 1) →₀ ℕ) : k2_wt w (I + J) = k2_wt w I + k2_wt w J := by
  simp only [k2_wt, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

theorem k2_wt_zero : k2_wt w 0 = 0 := by simp [k2_wt]

theorem k2_wt_single (i : Fin (m + 1)) : k2_wt w (Finsupp.single i 1) = w i := by
  classical
  simp [k2_wt, Finsupp.single_apply]

theorem coeff_euler_eq_weight_mul (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (WeightedEulerOperator w f) = (k2_wt w I : CC) * coeff I f := rfl

theorem k2_coeff_pi (k : ℤ) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (k2_pi w k f) = if k2_wt w I = k then coeff I f else 0 := rfl

theorem k2_coeff_int (k : ℤ) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I ((k : PS m CC) * f) = (k : CC) * coeff I f := by
  rw [show ((k : ℤ) : PS m CC) = C (k : CC) by simp, coeff_C_mul]

theorem isWeightHomogeneous_iff_coeff [CharZero CC] {f : PS m CC} {k : ℤ} :
    isWeightHomogeneous w f k ↔ ∀ I, k2_wt w I ≠ k → coeff I f = 0 := by
  constructor
  · intro h I hI
    have := congrArg (coeff I) h
    rw [coeff_euler_eq_weight_mul, k2_coeff_int] at this
    have h2 : ((k2_wt w I : CC) - k) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hI)
    exact (mul_eq_zero.mp (by linear_combination this : ((k2_wt w I : CC) - k) * coeff I f = 0)).resolve_left h2
  · intro h
    ext I
    rw [coeff_euler_eq_weight_mul, k2_coeff_int]
    by_cases hI : k2_wt w I = k
    · rw [hI]
    · rw [h I hI, mul_zero, mul_zero]

theorem weight_eq_of_isWeightHomogeneous [CharZero CC] {f : PS m CC} {k : ℤ} (h : isWeightHomogeneous w f k) {I : Fin (m + 1) →₀ ℕ}
    (hI : coeff I f ≠ 0) : k2_wt w I = k := by
  by_contra hk
  exact hI (isWeightHomogeneous_iff_coeff.mp h I hk)

theorem constantCoeff_eq_zero_of_isWeightHomogeneous [CharZero CC] {f : PS m CC} {k : ℤ} (h : isWeightHomogeneous w f k) (hk : k ≠ 0) : constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact isWeightHomogeneous_iff_coeff.mp h 0 (by rw [k2_wt_zero]; exact hk.symm)

theorem isWeightHomogeneous_of_eq {f : PS m CC} {k l : ℤ} (h : isWeightHomogeneous w f k) (e : k = l) : isWeightHomogeneous w f l := e ▸ h

theorem isWeightHomogeneous_zero (k : ℤ) : isWeightHomogeneous w (0 : PS m CC) k := by simp [isWeightHomogeneous, seriesEuler_zero]

theorem isWeightHomogeneous_one : isWeightHomogeneous w (1 : PS m CC) 0 := by simp [isWeightHomogeneous, seriesEuler_one]

theorem isWeightHomogeneous_neg {f : PS m CC} {k : ℤ} (h : isWeightHomogeneous w f k) : isWeightHomogeneous w (-f) k := by
  unfold isWeightHomogeneous at *
  rw [seriesEuler_neg, h]; ring

theorem isWeightHomogeneous_mul {f g : PS m CC} {k l : ℤ} (h : isWeightHomogeneous w f k) (h2 : isWeightHomogeneous w g l) : isWeightHomogeneous w (f * g) (k + l) := by
  unfold isWeightHomogeneous at *
  rw [seriesEuler_mul, h, h2]; push_cast; ring

theorem isWeightHomogeneous_weightComponent (k : ℤ) (f : PS m CC) : isWeightHomogeneous w (k2_pi w k f) k := by
  ext I
  rw [coeff_euler_eq_weight_mul, k2_coeff_int, k2_coeff_pi]
  split_ifs with hI
  · rw [hI]
  · simp

theorem k2_pi_add (k : ℤ) (f g : PS m CC) : k2_pi w k (f + g) = k2_pi w k f + k2_pi w k g := by
  ext I
  simp only [map_add, k2_coeff_pi]
  split_ifs <;> simp

theorem k2_pi_self [CharZero CC] {f : PS m CC} {k : ℤ} (h : isWeightHomogeneous w f k) : k2_pi w k f = f := by
  ext I
  rw [k2_coeff_pi]
  split_ifs with hI
  · rfl
  · exact (isWeightHomogeneous_iff_coeff.mp h I hI).symm

theorem k2_pi_mul [CharZero CC] {x : PS m CC} {q : ℤ} (h : isWeightHomogeneous w x q) (k : ℤ) (a : PS m CC) :
    k2_pi w (k + q) (a * x) = k2_pi w k a * x := by
  classical
  ext I
  rw [k2_coeff_pi, coeff_mul, coeff_mul]
  have key : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal I, coeff y.1 (k2_pi w k a) * coeff y.2 x =
      if k2_wt w I = k + q then coeff y.1 a * coeff y.2 x else 0 := by
    intro y hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    by_cases h0 : coeff y.2 x = 0
    · simp [h0]
    · have e := weight_eq_of_isWeightHomogeneous h h0
      rw [k2_coeff_pi, ← hy, k2_wt_add, e]
      by_cases h1 : k2_wt w y.1 = k
      · rw [if_pos h1, if_pos (by rw [h1])]
      · rw [if_neg h1, if_neg (by intro h2; exact h1 (by linarith)), zero_mul]
  rw [Finset.sum_congr rfl key]
  split_ifs <;> simp

theorem weightComponent_euler (k : ℤ) (f : PS m CC) : k2_pi w k (WeightedEulerOperator w f) = (k : PS m CC) * k2_pi w k f := by
  ext I
  rw [k2_coeff_int, k2_coeff_pi, k2_coeff_pi, coeff_euler_eq_weight_mul]
  split_ifs with hI
  · rw [hI]
  · simp

theorem k2_div2 [CharZero CC] {f x y a b : PS m CC} {e q q2 : ℤ} (hf : isWeightHomogeneous w f e) (hx : isWeightHomogeneous w x q)
    (hy : isWeightHomogeneous w y q2) (h : f = a * x + b * y) :
    ∃ a2 b2, isWeightHomogeneous w a2 (e - q) ∧ isWeightHomogeneous w b2 (e - q2) ∧ f = a2 * x + b2 * y := by
  refine ⟨k2_pi w (e - q) a, k2_pi w (e - q2) b, isWeightHomogeneous_weightComponent _ _, isWeightHomogeneous_weightComponent _ _, ?_⟩
  rw [← k2_pi_mul hx, ← k2_pi_mul hy, sub_add_cancel, sub_add_cancel, ← k2_pi_add, ← h, k2_pi_self hf]

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
