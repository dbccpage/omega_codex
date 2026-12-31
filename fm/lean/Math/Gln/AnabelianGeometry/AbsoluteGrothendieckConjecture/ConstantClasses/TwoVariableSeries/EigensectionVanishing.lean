import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

theorem eig_zero {A : Type} [CommRing A] [IsDomain A] [CharZero A] {R : ℕ}
    (T C : Matrix (Fin R) (Fin R) (PowerSeries A)) (hT : (1 - T) * T = (PowerSeries.X : PowerSeries A) • C) (x : A)
    (w : Fin R → PowerSeries A)
    (hw : ∀ i, PowerSeries.X * PowerSeries.derivative (R := A) (w i) + (T *ᵥ w) i =
      (1 + PowerSeries.C x * PowerSeries.X) * w i)
    (h0 : ∀ i, PowerSeries.coeff 0 (w i) = 0 ∧ PowerSeries.coeff 1 (w i) = 0) : w = 0 := by
  classical
  set T0 : Matrix (Fin R) (Fin R) A := T.map PowerSeries.constantCoeff with hT0
  have hidem : T0 * T0 = T0 := by
    have h := congrArg (PowerSeries.constantCoeff (R := A)).mapMatrix hT
    rw [map_mul, map_sub, map_one] at h
    have h2 : (PowerSeries.constantCoeff (R := A)).mapMatrix ((PowerSeries.X : PowerSeries A) • C) = 0 := by
      ext i j; simp
    rw [h2] at h
    have h3 : (1 - T0) * T0 = 0 := by simpa [hT0] using h
    rw [sub_mul, one_mul, sub_eq_zero] at h3
    exact h3.symm
  have key : ∀ k, ∀ i, PowerSeries.coeff k (w i) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | _ | k
    · exact fun i => (h0 i).1
    · exact fun i => (h0 i).2
    · set v : Fin R → A := fun j => PowerSeries.coeff (k + 2) (w j) with hv
      have hsum : ∀ i j, PowerSeries.coeff (k + 2) (T i j * w j) = T0 i j * v j := by
        intro i j
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, k + 2)]
        · simp [hT0, hv]
        · intro p hp hne
          have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have : p.2 < k + 2 := by
            rcases p with ⟨a, b⟩
            have h1' : a + b = k + 2 := h1
            have hne' : ¬ (a = 0 ∧ b = k + 2) := fun h => hne (by rw [h.1, h.2])
            show b < k + 2
            omega
          rw [ih p.2 this j, mul_zero]
        · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
      have heq : ∀ i, (T0 *ᵥ v) i = (-((k : A) + 1)) * v i := by
        intro i
        have h := congrArg (PowerSeries.coeff (k + 2)) (hw i)
        have hk1 := ih (k + 1) (by omega) i
        simp only [Matrix.mulVec, dotProduct, map_sum, map_add, add_mul, one_mul, mul_assoc,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hk1,
          mul_zero, add_zero, hsum] at h
        simp only [Matrix.mulVec, dotProduct]
        push_cast at h
        linear_combination h
      have hc : T0 *ᵥ v = (-((k : A) + 1)) • v := funext fun i => by rw [heq, Pi.smul_apply, smul_eq_mul]
      have h2 : T0 *ᵥ (T0 *ᵥ v) = T0 *ᵥ v := by rw [Matrix.mulVec_mulVec, hidem]
      rw [hc, Matrix.mulVec_smul, hc, smul_smul] at h2
      intro i
      have h3 := congrFun h2 i
      simp only [Pi.smul_apply, smul_eq_mul] at h3
      have h4 : ((k : A) + 1) * ((k : A) + 2) * v i = 0 := by linear_combination h3
      have hk1 : ((k : A) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk2 : ((k : A) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 (mul_ne_zero hk1 hk2)
      · exact h5
  funext i
  ext k
  simp [key]

end
end AbsoluteGrothendieck.ConstantClassPlane
