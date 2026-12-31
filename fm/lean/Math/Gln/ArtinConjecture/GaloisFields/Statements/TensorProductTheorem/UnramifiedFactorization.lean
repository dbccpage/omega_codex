import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.Pieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

section defs
variable {k : Fld} [NumberField k] [IsCMField k]
def FinitePlacesOver (E₀ : Finset (places k).V) : Finset (RamanujanSelberg.Pl k) := E₀.image (fun v => v.1) ∪ E₀.image fun v => conjOf v.1

def InModE (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (E₀ : Finset (places k).V) (τ : ArtinGalois.PW.Mem Tw i)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : Prop :=
  ∀ v ∈ E₀,
    (∀ (h : (places k).split v) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ → Wf (g.Qs v h).w ∈ σ₁.Wh (g.Qs v h).D.ψ ∧
      ConjugateWhittakerFunction (g.Qs v h).w Wf ∈ σ₂.Wh (g.Qs v h).D.ψ⁻¹) ∧
    (∀ (h : ¬ (places k).split v) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → Wf (g.Qi v h).w ∈ σ.Wh (g.Qi v h).Dx.ψ)
end defs

def TensorProductFinitePlaceSet : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ),
    IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
    ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ)
      (Wfs : Fin m → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), φ = ∑ j, φs j ∧
      ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (φs j) ∧ InModE g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ (Wfs j) ∧
        ∀ x z : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ FinitePlacesOver (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S), cpt w x = 1) → (∀ w, cI w z = 1) →
          (∀ w ∉ FinitePlacesOver (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S), cpt w z = 1) →
          (g.Z _).WhittakerCoefficientAt (φs j) (x * z) = B j x * ∏ w ∈ FinitePlacesOver (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S), Wfs j w (cpt w z)

def UnrFac : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i),
    (∃ φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ₀ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ₀ ∧ φ₀ ≠ 0) →
    ∃ Wo : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
      SphOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) Wo ∧ InWhittakerModelOffPlaces g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wo ∧
      ∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
        ∀ x z : RamanujanSelberg.G k (2 * n + 1), (∀ w ∉ FinitePlacesOver (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S), cpt w x = 1) → (∀ w, cI w z = 1) →
          (∀ w ∈ FinitePlacesOver (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S), cpt w z = 1) →
          (g.Z _).WhittakerCoefficientAt φ (x * z) = (g.Z _).WhittakerCoefficientAt φ x * ∏ᶠ (w : RamanujanSelberg.Pl k) (_ : w ∉ FinitePlacesOver (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S)), Wo w (cpt w z)
end ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation
