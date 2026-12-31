import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.UnramifiedFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.TensorProductOnePlace
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation

def TensorProductAtOnePlace : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (E₀ : Finset (places k).V) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ → IsKFiniteUnramifiedOff E₀ φ →
  ∀ w ∈ FinitePlacesOver E₀,
    ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ)
      (W : Fin m → GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), φ = ∑ j, φs j ∧
      ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff E₀ (φs j) ∧
        (∃ (r : ℕ) (c : Fin r → ℂ) (y : Fin r → GL (Fin (2 * n + 1)) (w.adicCompletion k)),
          ∀ x, (g.Z _).WhittakerCoefficientAt (φs j) x = ∑ l, c l * (g.Z _).WhittakerCoefficientAt φ (x * RamanujanSelberg.finitePlaceEmbedding w (y l))) ∧
        (∀ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)), IsFormOfMember τ φ₀ → ArtinGalois.Aut.Loc w φ₀ σ →
          W j ∈ σ.Wh ((g.Z (2 * n + 1)).ψl w)) ∧
        ∀ (x : RamanujanSelberg.G k (2 * n + 1)) (y : GL (Fin (2 * n + 1)) (w.adicCompletion k)), cpt w x = 1 →
          (g.Z _).WhittakerCoefficientAt (φs j) (x * RamanujanSelberg.finitePlaceEmbedding w y) = B j x * W j y

def ConjDual : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (v : (places k).V) (h : (places k).split v)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ),
    (∀ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (2 * n + 1)), IsFormOfMember τ φ₀ →
      ArtinGalois.Aut.Loc (conjOf (g.Qs v h).w) φ₀ σ →
      Wf (conjOf (g.Qs v h).w) ∈ σ.Wh ((g.Z (2 * n + 1)).ψl (conjOf (g.Qs v h).w))) →
    ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ → ConjugateWhittakerFunction (g.Qs v h).w Wf ∈ σ₂.Wh (g.Qs v h).D.ψ⁻¹

def TensorProductOfOnePlace : Prop := TensorProductAtOnePlace → ConjDual → ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation.TensorProductFinitePlaceSet
end ArtinGalois.AutomorphicHeckeAnalysis.TensorProductOnePlace
