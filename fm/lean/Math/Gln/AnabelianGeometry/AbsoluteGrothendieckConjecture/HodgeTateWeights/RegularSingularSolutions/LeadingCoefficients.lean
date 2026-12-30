import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
open AbsoluteGrothendieck.L0 Matrix
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}

theorem coeff_X_mul_derivative₅ (f : PowerSeries CC) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.X * PowerSeries.derivative (R := CC) f) = (j : CC) * PowerSeries.coeff j f := by
  cases j with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

theorem del_coeff_mul_low (f g : PowerSeries CC) (j : ℕ) (hg : ∀ k < j, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff j (f * g) = PowerSeries.constantCoeff f * PowerSeries.coeff j g := by
  have h1 : ∀ b ∈ Finset.HasAntidiagonal.antidiagonal j, b ≠ (0, j) →
      PowerSeries.coeff b.1 f * PowerSeries.coeff b.2 g = 0 := by
    rintro ⟨a, b⟩ hab hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb : b < j := by
      by_contra hb; exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [hg b hb, mul_zero]
  have h2 : (0, j) ∉ Finset.HasAntidiagonal.antidiagonal j →
      PowerSeries.coeff (0, j).1 f * PowerSeries.coeff (0, j).2 g = 0 := by
    intro h; simp at h
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, j) h1 h2, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem del_lead (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (w : Fin R → PowerSeries CC) (j : ℕ)
    (hw : ∀ i, ∀ k < j, PowerSeries.coeff k (w i) = 0) (hT : ThetaConnection T w = w) :
    (T.map PowerSeries.constantCoeff) *ᵥ (fun i => PowerSeries.coeff j (w i)) =
      (1 - (j : CC)) • (fun i => PowerSeries.coeff j (w i)) := by
  funext i
  have h := congrArg (fun v => PowerSeries.coeff j (v i)) hT
  simp only [ThetaConnection, map_add, coeff_X_mul_derivative₅, Matrix.mulVec, dotProduct, map_sum] at h
  rw [Finset.sum_congr rfl (fun l _ => del_coeff_mul_low (T i l) (w l) j (hw l))] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h

theorem del_lead_d (w dv : Fin R → PowerSeries CC) (j : ℕ)
    (hw : ∀ i, ∀ k < j, PowerSeries.coeff k (w i) = 0) (hdv : ∀ i, PowerSeries.constantCoeff (dv i) = 0)
    (hd : ∑ i, w i * dv i = 0) :
    ∑ i, PowerSeries.coeff j (w i) * PowerSeries.coeff 1 (dv i) = 0 := by
  have h := congrArg (PowerSeries.coeff (j + 1)) hd
  rw [map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : ∀ b ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), b ≠ (j, 1) →
      PowerSeries.coeff b.1 (w i) * PowerSeries.coeff b.2 (dv i) = 0 := by
    rintro ⟨a, b⟩ hab hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rcases lt_or_ge a j with ha | ha
    · rw [hw i a ha, zero_mul]
    · have hb : b = 0 := by
        by_contra hb; exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      subst hb
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hdv i, mul_zero]
  have h2 : (j, 1) ∉ Finset.HasAntidiagonal.antidiagonal (j + 1) →
      PowerSeries.coeff (j, 1).1 (w i) * PowerSeries.coeff (j, 1).2 (dv i) = 0 := by
    intro h; simp at h
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (j, 1) h1 h2]

theorem del_Th_comb (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) {r : ℕ}
    (u : Fin r → Fin R → PowerSeries CC) (c : Fin r → CC) (hu : ∀ l, ThetaConnection T (u l) = u l) :
    ThetaConnection T (∑ l, c l • u l) = (∑ l, c l • u l : Fin R → PowerSeries CC) := by
  have key : ∀ i, ThetaConnection T (∑ l, c l • u l) i = ∑ l, (c l • ThetaConnection T (u l) i : PowerSeries CC) := by
    intro i
    simp only [ThetaConnection, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, map_sum, Derivation.map_smul,
      Finset.mul_sum, mul_smul_comm, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    exact Finset.sum_comm
  funext i
  rw [key]
  simp only [hu, Finset.sum_apply, Pi.smul_apply]

theorem del_d_comb {r : ℕ} (u : Fin r → Fin R → PowerSeries CC) (dv : Fin R → PowerSeries CC)
    (c : Fin r → CC) (hd : ∀ l, ∑ i, u l i * dv i = 0) :
    ∑ i, (∑ l, c l • u l) i * dv i = 0 := by
  have h : ∑ i, (∑ l, c l • u l) i * dv i = ∑ l, c l • ∑ i, u l i * dv i := by
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
    exact Finset.sum_comm
  rw [h]
  simp [hd]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
