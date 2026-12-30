import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}

theorem coeff_Th (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (w : Fin R → PowerSeries CC) (r : Fin R)
    (n : ℕ) : coeff (n + 1) (ThetaConnection T w r) = ((n : CC) + 1) * coeff (n + 1) (w r) +
      ∑ r', ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), coeff q.1 (T r r') * coeff q.2 (w r') := by
  simp only [ThetaConnection, map_add]
  rw [coeff_succ_X_mul, coeff_derivative]
  simp only [Matrix.mulVec, dotProduct, map_sum, coeff_mul]
  push_cast
  ring

theorem coeff_succ_one_add_C_mul_X_mul (x : CC) (f : PowerSeries CC) (n : ℕ) :
    coeff (n + 1) ((1 + C x * X) * f) = coeff (n + 1) f + x * coeff n f := by
  rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

theorem eigensection_eq_zero_of_coeff_zero_one (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) {x : CC}
    (hT : T.map constantCoeff * T.map constantCoeff = T.map constantCoeff)
    (w : Fin R → PowerSeries CC) (hw : ∀ r, ThetaConnection T w r = (1 + C x * X) * w r)
    (h0 : ∀ r, coeff 0 (w r) = 0) (h1 : ∀ r, coeff 1 (w r) = 0) : w = 0 := by
  have key : ∀ n r, coeff n (w r) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · exact h0
      · exact h1
      set a : Fin R → CC := fun r => coeff (n + 2) (w r) with ha
      have e : ∀ r, ((n : CC) + 2) * a r + (T.map constantCoeff).mulVec a r = a r := by
        intro r
        have h := congrArg (coeff (n + 1 + 1)) (hw r)
        rw [coeff_Th, coeff_succ_one_add_C_mul_X_mul, ih (n + 1) (by omega) r, mul_zero, add_zero] at h
        have hs : ∀ r', ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1 + 1), coeff q.1 (T r r') * coeff q.2 (w r') =
            constantCoeff (T r r') * a r' := by
          intro r'
          rw [Finset.sum_eq_single_of_mem ((0 : ℕ), n + 1 + 1) (by simp)]
          · rw [coeff_zero_eq_constantCoeff_apply]
          · rintro ⟨i, j⟩ hij hne
            have hij' : i + j = n + 1 + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
            have hi : i ≠ 0 := by
              rintro rfl
              exact hne (by simp at hij'; simp [hij'])
            rw [ih j (by omega) r', mul_zero]
        simp only [hs] at h
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ha]
        push_cast at h ⊢
        linear_combination h
      set T0 := T.map constantCoeff
      have e' : ((n : CC) + 2) • a + T0.mulVec a = a := funext fun r => by simpa using e r
      have e2 := congrArg T0.mulVec e'
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hT] at e2
      have hTa : T0.mulVec a = 0 := by
        have : ((n : CC) + 2) • T0.mulVec a = 0 := by
          have := congrArg (· - T0.mulVec a) e2
          simpa using this
        have hn : ((n : CC) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
        exact (smul_eq_zero.mp this).resolve_left hn
      rw [hTa, add_zero] at e'
      have hn : ((n : CC) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      have : ((n : CC) + 1) • a = 0 := by
        have := congrArg (· - a) e'
        simp only [sub_self] at this
        rw [← this]; module
      intro r
      have := congrFun this r
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hn
  funext r
  exact PowerSeries.ext fun n => by simpa using key n r

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
