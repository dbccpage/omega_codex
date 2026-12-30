import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.CentralCharacterLocalLaws
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalCentralDeterminant

theorem whittaker_apply_centre {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) {χ : x.Kˣ →* ℂˣ} (hχ : σ.IsCentralCharacter χ)
    {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) (z : x.Kˣ) :
    W (RamanujanSelberg.blockScalarDiagonal n z) = (χ z : ℂ) * W 1 := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  show Λ (σ.π (RamanujanSelberg.blockScalarDiagonal n z) a) = (χ z : ℂ) * Λ (σ.π 1 a)
  rw [hχ z a, map_one, Module.End.one_apply, map_smul, smul_eq_mul]

theorem scalarGL_inv₂ {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal (n := n) n z)⁻¹ = RamanujanSelberg.blockScalarDiagonal (n := n) n z⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← ArtinGaloisProofs.F8B_cen.scalarGL_mul₃, mul_inv_cancel, ArtinGaloisProofs.F8B_cen.scalarGL_one₂])

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : ArtinGalois.EllipticWhittakerLocal.Glob F k}

theorem WPhi_dia_eq_centralCharacter_inv_mul (Q : ArtinGalois.EllipticWhittakerLocal.QS G) {n : ℕ} (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (ωv : Q.x.Kˣ →* ℂˣ)
    (hT : Q.Test ωv Φ) (z : Q.x.Kˣ) (g₂ : Q.x.G n) :
    Q.SplitWhittakerOfTestFunction Φ (RamanujanSelberg.blockScalarDiagonal n z) g₂ = (ωv z⁻¹ : ℂ) * Q.SplitWhittakerOfTestFunction Φ 1 g₂ := by
  unfold ArtinGalois.EllipticWhittakerLocal.QS.SplitWhittakerOfTestFunction
  rw [← integral_const_mul]
  congr 1
  funext b
  have e : ((RamanujanSelberg.blockScalarDiagonal n z : Q.x.G n) : Matrix (Fin n) (Fin n) Q.x.K)⁻¹ * (Q.uT b)⁻¹ * g₂.val =
      ((z⁻¹ : Q.x.Kˣ) : Q.x.K) • (((1 : Q.x.G n) : Matrix (Fin n) (Fin n) Q.x.K)⁻¹ * (Q.uT b)⁻¹ * g₂.val) := by
    rw [← Matrix.coe_units_inv, scalarGL_inv₂, ArtinGaloisProofs.F8B_cen.val_scalarGL, Units.val_one, inv_one, one_mul,
      ← Matrix.smul_eq_diagonal_mul, Matrix.smul_mul]
  rw [e, hT.2.2, mul_assoc]

end
end ArtinGaloisProofs.LocalCentralDeterminant
