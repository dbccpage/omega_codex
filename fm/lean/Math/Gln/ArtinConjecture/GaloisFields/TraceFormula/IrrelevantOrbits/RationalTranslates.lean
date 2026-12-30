import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.OrbitPoints
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev Gam (k : Fld) [NumberField k] (N : ℕ) : Subgroup (AdelicUpperUnipotent k N) := (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)

def orbitUnitriangularTransporter (g : GlobalChoices k) {N : ℕ} {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) : GL (Fin N) k := (orbit_point_eq_scalar_mul_act_unitriangular g s.2).choose
theorem orbitUnitriangularTransporter_mem (g : GlobalChoices k) {N : ℕ} {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) : ι k N (orbitUnitriangularTransporter g s) ∈ AdelicUpperUnipotent k N :=
  (orbit_point_eq_scalar_mul_act_unitriangular g s.2).choose_spec.1
theorem orbitUnitriangularTransporter_spec (g : GlobalChoices k) {N : ℕ} {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) :
    ∃ w : kˣ, w.val * IsCMField.complexConj k w.val = 1 ∧
      s.1.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) * g.act s₀.out.1.1 (ι k N (orbitUnitriangularTransporter g s)) :=
  (orbit_point_eq_scalar_mul_act_unitriangular g s.2).choose_spec.2
def rho (g : GlobalChoices k) {N : ℕ} {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) : Gam k N :=
  ⟨⟨ι k N (orbitUnitriangularTransporter g s), orbitUnitriangularTransporter_mem g s⟩, MonoidHom.mem_range.mpr ⟨orbitUnitriangularTransporter g s, rfl⟩⟩


theorem phi_rho (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hinv : ∀ x, g.c (g.c x) = x)
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) (x : RamanujanSelberg.G k N) :
    Φ (g.act s.1.out.1.1 x) = Φ (g.act s₀.out.1.1 (ι k N (orbitUnitriangularTransporter g s) * x)) := by
  obtain ⟨w, hw, he⟩ := orbitUnitriangularTransporter_spec g s
  rw [he, act_adelicScalar_mul, act_mul]
  exact descentField1 _ w (act_mem_symmetricSpace₂ g hinv (act_mem_symmetricSpace₂ g hinv s₀.out.2 _) _ |> fun h => by
    rw [act_mul] at h; exact h) hw

theorem fU_rho_smul (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hinv : ∀ x, g.c (g.c x) = x)
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) (u : AdelicUpperUnipotent k N) :
    fU g Φ s₀ (rho g s • u) = Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹ := by
  unfold fU
  rw [phi_rho g Φ hinv descentField1 s u.1]
  congr 2
  show (g.Z N).χ (ι k N (orbitUnitriangularTransporter g s) * u.1) = (g.Z N).χ u.1
  rw [chi_mul _ (orbitUnitriangularTransporter_mem g s) u.2, chi_rat, one_mul]
end ArtinGaloisProofs.NoncontributingOrbits
