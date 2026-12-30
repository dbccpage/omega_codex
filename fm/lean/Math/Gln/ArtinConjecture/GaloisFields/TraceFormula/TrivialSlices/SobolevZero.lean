import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceMeasureTransport
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.TruncatedMeasures
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.L9

theorem der_zero {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} (l : List (LieAlgebraBasisIndex k r)) :
    der l (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l 0) = 0
    rw [ih]; funext g; simp [RamanujanSelberg.lie]

theorem sobolev_zero₂ {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} (Z : Fix k r) (j : ℕ) :
    Z.Sob j 0 (0 : RamanujanSelberg.G k r → ℂ) := by
  intro l hl
  rw [der_zero]
  refine ⟨continuous_const, by simp, fun _ a g => ?_⟩
  simp

theorem P_zero {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) : Z.P (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  funext g; simp [Fix.P]

theorem lev_zero {k : Type} [Field k] [NumberField k] {r : ℕ} : Lev 1 (0 : RamanujanSelberg.G k r → ℂ) := fun _ _ _ _ => rfl

theorem sobolev_max_zero₂ {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} (Z : Fix k r) {j : ℕ} {B : ℝ}
    {w : RamanujanSelberg.G k r → ℂ} (h : Z.Sob j B w) : Z.Sob j (max B 0) w := by
  intro l hl
  obtain ⟨h1, h2, h3⟩ := h l hl
  exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), h3⟩

end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
