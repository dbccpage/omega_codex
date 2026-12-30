import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.OBad
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
def Orb {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (s₀ : g.RationalSymmetricSpaceModCenter N) : Set (g.RationalSymmetricSpaceModCenter N) :=
  {s | ∃ (u v : Matrix (Fin N) (Fin N) k) (z : k), ArtinGalois.KA.IsUpperUnitriangular₆ u ∧ v * u = 1 ∧ z * IsCMField.complexConj k z = 1 ∧
    v * representativeRationalMatrix g s₀ * conjMatrix₂ u = z • representativeRationalMatrix g s}
def OrbVan : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (s₀ : g.RationalSymmetricSpaceModCenter N),
  ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → OrbitSumAbsolutelyConverges g Φ →
  (∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
    Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s) →
  ArtinGalois.AutomorphicHeckeAnalysis.Vn.IsNonContributing (representativeRationalMatrix g s₀) → partI g Φ (Orb g s₀) = 0

abbrev RationalUnipotentSubgroup₂ (k : Fld) [NumberField k] (N : ℕ) : Subgroup (AdelicUpperUnipotent k N) := (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)

theorem adelicScalarMatrix_mul {k : Fld} [NumberField k] {N : ℕ} (a b : (RamanujanSelberg.Ad k)ˣ) :
    (RamanujanSelberg.blockScalarDiagonal N (a * b) : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N a * RamanujanSelberg.blockScalarDiagonal N b := by
  ext i j
  simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem adelicScalarMatrix_comm {k : Fld} [NumberField k] {N : ℕ} (t : (RamanujanSelberg.Ad k)ˣ) (Y : RamanujanSelberg.G k N) :
    RamanujanSelberg.blockScalarDiagonal N t * Y = Y * RamanujanSelberg.blockScalarDiagonal N t := by
  ext i j
  simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, i.isLt, j.isLt, if_true]
  ring

theorem act_mul' {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (X a b : RamanujanSelberg.G k N) :
    g.act (g.act X a) b = g.act X (a * b) := by
  simp only [GlobalChoices.act, GlobalChoices.bar, map_mul, _root_.mul_inv_rev, mul_assoc]

theorem act_dia_mul {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (t : (RamanujanSelberg.Ad k)ˣ) (X u : RamanujanSelberg.G k N) :
    g.act (RamanujanSelberg.blockScalarDiagonal N t * X) u = RamanujanSelberg.blockScalarDiagonal N t * g.act X u := by
  unfold GlobalChoices.act
  rw [← mul_assoc u⁻¹, ← adelicScalarMatrix_comm t u⁻¹]; simp only [mul_assoc]

def UnipotentStabiliserModCentre {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (s₀ : g.RationalSymmetricSpaceModCenter N) : Subgroup (AdelicUpperUnipotent k N) where
  carrier := {γ | γ ∈ RationalUnipotentSubgroup₂ k N ∧ ∃ w : kˣ, w.val * IsCMField.complexConj k w.val = 1 ∧
    g.act s₀.out.1.1 γ.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) * s₀.out.1.1}
  mul_mem' := by
    rintro a b ⟨ha, w, hw, hwa⟩ ⟨hb, w', hw', hwb⟩
    refine ⟨(RationalUnipotentSubgroup₂ k N).mul_mem ha hb, w * w', ?_, ?_⟩
    · simp only [Units.val_mul, map_mul]
      calc w.val * w'.val * (IsCMField.complexConj k w.val * IsCMField.complexConj k w'.val)
          = (w.val * IsCMField.complexConj k w.val) * (w'.val * IsCMField.complexConj k w'.val) := by ring
        _ = 1 := by rw [hw, hw', mul_one]
    · show g.act s₀.out.1.1 (a.1 * b.1) = _
      rw [← act_mul', hwa, act_dia_mul, hwb, ← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul]
  one_mem' := by
    refine ⟨(RationalUnipotentSubgroup₂ k N).one_mem, 1, by simp, ?_⟩
    show g.act s₀.out.1.1 1 = _
    simp [GlobalChoices.act, GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal]
    ext i j; simp
  inv_mem' := by
    rintro a ⟨ha, w, hw, hwa⟩
    refine ⟨(RationalUnipotentSubgroup₂ k N).inv_mem ha, w⁻¹, ?_, ?_⟩
    · simp only [Units.val_inv_eq_inv_val, map_inv₀]
      rw [← mul_inv, hw, inv_one]
    · show g.act s₀.out.1.1 (a.1)⁻¹ = _
      have h1 : g.act (g.act s₀.out.1.1 a.1) (a.1)⁻¹ = s₀.out.1.1 := by
        rw [act_mul', mul_inv_cancel]; simp [GlobalChoices.act, GlobalChoices.bar]
      rw [hwa, act_dia_mul] at h1
      calc g.act s₀.out.1.1 (a.1)⁻¹
          = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w⁻¹) *
            (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) * g.act s₀.out.1.1 (a.1)⁻¹) := by
            rw [← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul, inv_mul_cancel, map_one]
            simp [RamanujanSelberg.blockScalarDiagonal]; ext i j; simp
        _ = _ := by rw [h1]

def fU {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (s₀ : g.RationalSymmetricSpaceModCenter N) (u : AdelicUpperUnipotent k N) : ℂ :=
  Φ (g.act s₀.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹

def NoncontributingOrbitVanishing₂ : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (s₀ : g.RationalSymmetricSpaceModCenter N)
  (E : Set (AdelicUpperUnipotent k N)), ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → OrbitSumAbsolutelyConverges g Φ →
  (∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
    Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s) →
  ArtinGalois.AutomorphicHeckeAnalysis.Vn.IsNonContributing (representativeRationalMatrix g s₀) → IsFundamentalDomain (UnipotentStabiliserModCentre g s₀) E (g.Z N).μU →
  IntegrableOn (fU g Φ s₀) E (g.Z N).μU → ∫ u in E, fU g Φ s₀ u ∂(g.Z N).μU = 0
end ArtinGalois.AutomorphicHeckeAnalysis.OBad
