import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.PeriodImpliesMember
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.EigenfunctionIndependence
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralFamilyMembership
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem adelicScalar_comm_satake {k : Type} [Field k] [NumberField k] {N : ℕ} (u : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) :
    RamanujanSelberg.blockScalarDiagonal N u * x = x * RamanujanSelberg.blockScalarDiagonal N u := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem bar_adelicScalar_eq_self {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (u : (RamanujanSelberg.Ad k)ˣ) (hu : g.c u.val = u.val) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N u : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N u := by
  ext i j
  simp only [GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal, Matrix.GeneralLinearGroup.map_apply]
  rw [Matrix.diagonal_apply]
  split_ifs <;> simp [hu]

theorem theta_center {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ)
    (u : (RamanujanSelberg.Ad k)ˣ) (hu : g.c u.val = u.val) (x : RamanujanSelberg.G k N) :
    g.θ Φ (RamanujanSelberg.blockScalarDiagonal N u * x) = g.θ Φ x := by
  unfold GlobalChoices.θ
  congr 1
  funext s
  congr 1
  have hb : g.bar (RamanujanSelberg.blockScalarDiagonal N u * x) = RamanujanSelberg.blockScalarDiagonal N u * g.bar x := by
    have e : g.bar (RamanujanSelberg.blockScalarDiagonal N u * x) = g.bar (RamanujanSelberg.blockScalarDiagonal N u : RamanujanSelberg.G k N) * g.bar x := by simp only [GlobalChoices.bar, map_mul]
    rw [e, bar_adelicScalar_eq_self g u hu]
  unfold GlobalChoices.act
  rw [hb, mul_inv_rev]
  have hc := adelicScalar_comm_satake u (s.out.1.1)
  calc x⁻¹ * (RamanujanSelberg.blockScalarDiagonal N u)⁻¹ * s.out.1.1 * (RamanujanSelberg.blockScalarDiagonal N u * g.bar x)
      = x⁻¹ * ((RamanujanSelberg.blockScalarDiagonal N u)⁻¹ * (RamanujanSelberg.blockScalarDiagonal N u * s.out.1.1)) * g.bar x := by rw [hc]; group
    _ = x⁻¹ * s.out.1.1 * g.bar x := by rw [inv_mul_cancel_left]

theorem sat_transl {k : Type} [Field k] [NumberField k] {N : ℕ} (v : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k N → ℂ) (a : Multiset ℂ)
    (d : RamanujanSelberg.G k N) (h : RamanujanSelberg.Sat v φ a) : RamanujanSelberg.Sat v (fun z => φ (d * z)) a := by
  refine ⟨h.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [← mul_assoc]; exact h.2.1 k hk (d * g)
  · have := h.2.2 ϖ hϖ i hi (d * g)
    simp only [RamanujanSelberg.hecke, ← mul_assoc] at this ⊢
    exact this
end ArtinGaloisProofs.SpectralFamilyMembership
