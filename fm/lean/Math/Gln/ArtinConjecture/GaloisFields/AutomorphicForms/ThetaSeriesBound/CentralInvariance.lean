import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.StatementKey
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

omit [IsCMField k] in
theorem adelicScalar_comm_theta (z : (RamanujanSelberg.Ad k)ˣ) (y : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N z * y = y * RamanujanSelberg.blockScalarDiagonal N z := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem bar_scalar_of_fixed (g : GlobalChoices k) (z : (RamanujanSelberg.Ad k)ˣ) (hz : g.c z.val = z.val) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N z := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases h : i = j
  · subst h; simp [GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal, hz]
  · simp [GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal, h]

theorem act_mul_scalar_of_fixed (g : GlobalChoices k) (z : (RamanujanSelberg.Ad k)ˣ) (hz : g.c z.val = z.val) (s x : RamanujanSelberg.G k N) :
    g.act s (x * RamanujanSelberg.blockScalarDiagonal N z) = g.act s x := by
  have hb : g.bar (x * RamanujanSelberg.blockScalarDiagonal N z) = g.bar x * RamanujanSelberg.blockScalarDiagonal N z := by
    have h2 := bar_scalar_of_fixed (N := N) g z hz
    simp only [GlobalChoices.bar] at h2 ⊢; rw [map_mul, h2]
  simp only [GlobalChoices.act, hb, mul_inv_rev]
  rw [show (RamanujanSelberg.blockScalarDiagonal N z)⁻¹ * x⁻¹ * s * (g.bar x * RamanujanSelberg.blockScalarDiagonal N z) = (RamanujanSelberg.blockScalarDiagonal N z)⁻¹ * ((x⁻¹ * s * g.bar x) * RamanujanSelberg.blockScalarDiagonal N z) by group,
    ← adelicScalar_comm_theta z (x⁻¹ * s * g.bar x), ← mul_assoc, inv_mul_cancel, one_mul]

theorem theta_mul_dia_of_conj_eq (g : GlobalChoices k) (Φ : RamanujanSelberg.G k N → ℂ) (z : (RamanujanSelberg.Ad k)ˣ) (hz : g.c z.val = z.val) (x : RamanujanSelberg.G k N) :
    g.θ Φ (x * RamanujanSelberg.blockScalarDiagonal N z) = g.θ Φ x := by
  simp only [GlobalChoices.θ, act_mul_scalar_of_fixed g z hz]

theorem cen_part (g : GlobalChoices k) (Φ : RamanujanSelberg.G k N → ℂ) (t : RamanujanSelberg.G k N) (z : (RamanujanSelberg.Ad k)ˣ) (hz : g.c z.val = z.val) (y : RamanujanSelberg.G k N) :
    g.θ Φ (y * RamanujanSelberg.blockScalarDiagonal N z * t⁻¹) = g.θ Φ (y * t⁻¹) := by
  rw [mul_assoc, adelicScalar_comm_theta z t⁻¹, ← mul_assoc, theta_mul_dia_of_conj_eq g Φ z hz]

end ArtinGaloisProofs.ThetaCentralInvariance
