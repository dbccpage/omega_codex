import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
set_option autoImplicit false
open scoped Classical
open DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.PotentiallyCrystallineBreaks
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem compoundMatrix_mul₂ {n : ℕ} (i : ℕ) (A B : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) :
    exteriorPowerMatrix₂ i (A * B) = exteriorPowerMatrix₂ i A * exteriorPowerMatrix₂ i B := PeriodModule.CauchyBinetCompoundMatrix.cmp_mul A B

theorem compoundMatrix_one {n : ℕ} (i : ℕ) : exteriorPowerMatrix₂ i (1 : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) = 1 := PeriodModule.CompoundMinorVanishing.cmp_one

theorem isUnit_twistedExteriorPowerMatrix {n : ℕ} (κ i : ℕ) (U : LocalGaloisMatrixFunction p n) (g : Γ p) :
    IsUnit (((localCyclotomicCharacter g : PadicAlgClosure p) ^ (κ * i * (n - i) / 2)) • (exteriorPowerMatrix₂ i (U g).val).submatrix
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse
    (B := ((localCyclotomicCharacter g : PadicAlgClosure p) ^ (κ * i * (n - i) / 2))⁻¹ • (exteriorPowerMatrix₂ i (U g)⁻¹.val).submatrix
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm) ?_)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.submatrix_mul_equiv, ← compoundMatrix_mul₂,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, compoundMatrix_one, Matrix.submatrix_one_equiv,
    mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _)), one_smul]

theorem twistedExteriorPower_val₂ {n : ℕ} (κ i : ℕ) (U : LocalGaloisMatrixFunction p n) (g : Γ p) :
    ((TwistedExteriorPower κ i U g : GL _ (PadicAlgClosure p)) : Matrix _ _ (PadicAlgClosure p)) = ((localCyclotomicCharacter g : PadicAlgClosure p) ^ (κ * i * (n - i) / 2)) •
      (exteriorPowerMatrix₂ i (U g).val).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm := by
  unfold TwistedExteriorPower
  simp only
  rw [dif_pos (isUnit_twistedExteriorPowerMatrix κ i U g)]
  rfl

theorem twistedExteriorPower_mul {n : ℕ} (κ i : ℕ) {H : Subgroup (Γ p)} {U : LocalGaloisMatrixFunction p n}
    (hom : ∀ a ∈ H, ∀ b ∈ H, U (a * b) = U a * U b) :
    ∀ a ∈ H, ∀ b ∈ H, TwistedExteriorPower κ i U (a * b) = TwistedExteriorPower κ i U a * TwistedExteriorPower κ i U b := by
  intro a ha b hb
  refine Units.ext ?_
  have e : (localCyclotomicCharacter (a * b) : PadicAlgClosure p) = localCyclotomicCharacter a * localCyclotomicCharacter b := by
    rw [show localCyclotomicCharacter (a * b) = localCyclotomicCharacter a * localCyclotomicCharacter b from PadicHodge.cyclotomicCharacter_map_mul a b, Units.val_mul]
  rw [Units.val_mul, twistedExteriorPower_val₂, twistedExteriorPower_val₂, twistedExteriorPower_val₂, hom a ha b hb, Units.val_mul, compoundMatrix_mul₂, e, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.submatrix_mul_equiv, mul_pow]

theorem continuous_compoundMatrix {n : ℕ} (i : ℕ) : Continuous fun A : Matrix (Fin n) (Fin n) (PadicAlgClosure p) => exteriorPowerMatrix₂ i A := by
  unfold exteriorPowerMatrix₂
  exact continuous_pi fun I => continuous_pi fun J => (continuous_id.matrix_submatrix _ _).matrix_det

theorem isRepL_twistedExteriorPower {n : ℕ} (κ i : ℕ) {H : Subgroup (Γ p)} {U : LocalGaloisMatrixFunction p n} (hU : IsContinuousRepOnOpenSubgroup H U) :
    IsContinuousRepOnOpenSubgroup H (TwistedExteriorPower κ i U) := by
  refine ⟨hU.1, twistedExteriorPower_mul κ i hU.2.1, ?_⟩
  have ce : Continuous fun g : Γ p => (localCyclotomicCharacter g : PadicAlgClosure p) ^ (κ * i * (n - i) / 2) := by
    have := PadicHodge.W.cont_eps (p := p) ((κ * i * (n - i) / 2 : ℕ) : ℤ)
    simp only [zpow_natCast, Units.val_pow_eq_pow_val] at this
    exact this
  have cE := ((continuous_compoundMatrix (p := p) (n := n) i).matrix_submatrix
    (Fintype.equivFin {I : Finset (Fin n) // I.card = i}).symm (Fintype.equivFin _).symm)
  have : (fun g => (TwistedExteriorPower κ i U g).val) = fun g =>
      ((localCyclotomicCharacter g : PadicAlgClosure p) ^ (κ * i * (n - i) / 2)) •
        (exteriorPowerMatrix₂ i (U g).val).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm :=
    funext (twistedExteriorPower_val₂ κ i U)
  change ContinuousOn (fun g => (TwistedExteriorPower κ i U g).val) H
  rw [this]
  exact ce.continuousOn.smul (cE.comp_continuousOn hU.2.2)

end
end ArtinGaloisProofs.PotentiallyCrystallineBreaks
