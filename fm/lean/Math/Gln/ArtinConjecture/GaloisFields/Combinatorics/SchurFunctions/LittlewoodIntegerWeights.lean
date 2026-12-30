import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.JacobiTrudiHomogeneity
set_option autoImplicit false
open Finset
noncomputable section
namespace ArtinGaloisProofs.LittlewoodIdentityIntegerWeights

def lift {m : ℕ} (b : {b : Fin m → ℕ // Antitone b}) : ArtinGaloisProofs.LittlewoodSchurIdentity.PaddedPartition m :=
  ⟨fun i => if h : i.val < m then b.1 ⟨i.val, h⟩ else 0, fun i j hij => by
    simp only
    by_cases hj : j.val < m
    · have hi : i.val < m := lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hij) hj
      rw [dif_pos hj, dif_pos hi]
      exact b.2 (Fin.le_iff_val_le_val.2 (Fin.le_iff_val_le_val.1 hij))
    · rw [dif_neg hj]; exact Nat.zero_le _,
   by simp⟩

def eqv (m : ℕ) : {b : Fin m → ℕ // Antitone b} ≃ ArtinGaloisProofs.LittlewoodSchurIdentity.PaddedPartition m where
  toFun := lift
  invFun l := ⟨fun i => l.1 i.castSucc, fun i j h => l.2.1 (Fin.castSucc_le_castSucc_iff.2 h)⟩
  left_inv b := Subtype.ext (funext fun i => by simp [lift])
  right_inv l := Subtype.ext (funext fun i => by
    simp only [lift]
    split_ifs with h
    · rfl
    · have e : i = Fin.last m := Fin.ext (by simp; omega)
      rw [e, l.2.2])

theorem toDominant_equiv_val {m : ℕ} (b : {b : Fin m → ℕ // Antitone b}) :
    (ArtinGaloisProofs.LittlewoodSchurIdentity.toD (eqv m b)).1 = ArtinGaloisProofs.CauchyIdentityIntegerWeights.ex b.1 := by
  funext i
  show (((lift b).1 i : ℕ) : ℤ) = _
  simp only [lift, ArtinGaloisProofs.CauchyIdentityIntegerWeights.ex]
  split_ifs <;> simp

end ArtinGaloisProofs.LittlewoodIdentityIntegerWeights

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.weightedLittlewoodIdentity_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.WeightedLittlewoodIdentity := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.WeightedLittlewoodIdentity
  intro m α q hq hα
  have qp : (0 : ℝ) < q := by linarith
  have q0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 qp.ne'
  set y : Fin (m + 1) → ℂ := fun i => (q : ℂ)⁻¹ * α i with hy
  have hy1 : ∀ i, ‖y i‖ < 1 := fun i => by
    simp only [y, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos qp]
    calc q⁻¹ * ‖α i‖ ≤ q⁻¹ * 1 := by gcongr; exact hα i
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hq
  have h := ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.truncatedLittlewoodIdentity_holds m y hy1
  rw [← (ArtinGaloisProofs.LittlewoodIdentityIntegerWeights.eqv m).hasSum_iff] at h
  convert h using 1
  · funext b
    simp only [Function.comp_apply]
    rw [ArtinGaloisProofs.LittlewoodSchurIdentity.schur_eq, ArtinGaloisProofs.CauchyIdentityIntegerWeights.schurIntWeight_ext0, ArtinGaloisProofs.LittlewoodIdentityIntegerWeights.toDominant_equiv_val,
      ArtinGaloisProofs.LittlewoodIdentityIntegerWeights.jacobiTrudi_const_mul (inv_ne_zero q0), ArtinGaloisProofs.CauchyIdentityIntegerWeights.sum_ex, inv_zpow']
  · have hp : ∏ i, y i = (∏ i, α i) / (q : ℂ) ^ (m + 1) := by
      simp only [y, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow]
      ring
    have h2 : ∀ i, α i / (q : ℂ) = y i := fun i => by simp only [y]; ring
    have h3 : ∀ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2},
        α p.1.1 * α p.1.2 / (q : ℂ) ^ 2 = y p.1.1 * y p.1.2 := fun p => by simp only [y]; ring
    rw [hp]
    simp only [h2, h3]
