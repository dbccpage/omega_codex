import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.ResidueLimit
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpanCentralCharacter
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces ArtinGalois.AutomorphicHeckeAnalysis.LocalZetaIntegralPieces ArtinGalois.AutomorphicHeckeAnalysis.GlobalRankinSelbergIntegral ArtinGalois.AutomorphicHeckeAnalysis.RankinSelbergResidueModel

def VectorSmoothCuspForm : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (E₀ : Finset (places k).V)
    (f φ₀ : RamanujanSelberg.G k N → ℂ) (y : RamanujanSelberg.G k N), φ₀ ∈ ArtinGalois.Aut.SatakeSpan f → IsArchimedeanKFinite φ₀ → IsKFiniteUnramifiedOff E₀ (fun x => φ₀ (x * y)) →
  RankinSelbergTheory.IsSmoothBoundedCuspidal (tr fun x => φ₀ (x * y)) ∧ RankinSelbergTheory.IsSmoothBoundedCuspidal (trc fun x => φ₀ (x * y))

def UnitaryCentralCharacterOfSatake : Prop := ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (f f' : RamanujanSelberg.G k N → ℂ),
  (∀ᶠ u in cofinite, ∃ a, RamanujanSelberg.Sat u f a ∧ RamanujanSelberg.Sat u f' a) → ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan f ⊔ ArtinGalois.Aut.SatakeSpan f', ∀ g, ψ (RamanujanSelberg.blockScalarDiagonal N z * g) = c * ψ g

def B2b : Prop := VectorSmoothCuspForm → UnitaryCentralCharacterOfSatake → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k),
  Tw.N = 2 * n + 1 → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → TrK τ φ → ∀ E₀ : Finset (places k).V, IsKFiniteUnramifiedOff E₀ φ →
      RankinSelbergTheory.IsSmoothBoundedCuspidal (tr φ) ∧ RankinSelbergTheory.IsSmoothBoundedCuspidal (trc φ)) ∧
    ∀ φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsVectorOfMember τ φ' → TrK τ φ → TrK τ φ' → ∀ (t : ℝ) (x : RankinSelbergTheory.G k (2 * n + 1)),
      tr φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) * trc φ' (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) = tr φ x * trc φ' x

end ArtinGalois.AutomorphicHeckeAnalysis.SpanCentralCharacter
