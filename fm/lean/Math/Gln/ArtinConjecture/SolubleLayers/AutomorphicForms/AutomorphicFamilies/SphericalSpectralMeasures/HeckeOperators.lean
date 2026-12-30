import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalL2Model
noncomputable section
namespace ArtinSoluble.X.Fr.SphericalSpectralMeasure
open NumberField MeasureTheory Filter ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem exists_model (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H), Nonempty (Model Z Sg H) :=
  let ⟨H, a, b, c, M, _⟩ := CalcR.exists_model Z Sg; ⟨H, a, b, c, ⟨M⟩⟩

end ArtinSoluble.X.Fr.SphericalSpectralMeasure
