import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.OnePlace
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.OnePlaceTensorGlobalInput
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation

def GoodVectorIsotypicSum : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (E₀ : Finset (places k).V) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ → IsKFiniteUnramifiedOff E₀ φ →
  ∀ w ∈ FinitePlacesOver E₀,
    ∃ (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)) (m : ℕ) (Tj : Fin m → σ.V →ₗ[ℂ] (RamanujanSelberg.G k (2 * n + 1) → ℂ)) (a : Fin m → σ.V),
      (∀ j (y : GL (Fin (2 * n + 1)) (w.adicCompletion k)) b x, Tj j (σ.π y b) x = Tj j b (x * RamanujanSelberg.finitePlaceEmbedding w y)) ∧
      (∀ j b, IsVectorOfMember τ (Tj j b)) ∧ φ = ∑ j, Tj j (a j) ∧
      (∀ j, ∃ (r : ℕ) (c : Fin r → ℂ) (y : Fin r → GL (Fin (2 * n + 1)) (w.adicCompletion k)),
        Tj j (a j) = fun x => ∑ l, c l * φ (x * RamanujanSelberg.finitePlaceEmbedding w (y l))) ∧
      ∀ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)), IsFormOfMember τ φ₀ → ArtinGalois.Aut.Loc w φ₀ σ' → σ.Iso σ'

def TensorProductAtOnePlaceOfIso : Prop := GoodVectorIsotypicSum → ArtinGalois.AutomorphicHeckeAnalysis.TensorProductOnePlace.TensorProductAtOnePlace
end ArtinGalois.AutomorphicHeckeAnalysis.OnePlaceTensorGlobalInput
