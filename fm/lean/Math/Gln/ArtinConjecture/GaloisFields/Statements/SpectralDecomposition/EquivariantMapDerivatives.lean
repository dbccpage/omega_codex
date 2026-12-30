import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Hd
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def EquivariantMapCommutesDerivatives : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (ι : Type)
  (Ψ : ι → (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k r → ℂ)),
  (∀ φ ∈ V, IsSmoothAutomorphicModerateGrowth φ ∧ (∀ g : RamanujanSelberg.G k r, (fun a => φ (a * g)) ∈ V) ∧ (∀ l, der l φ ∈ V) ∧
    ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V) →
  V ≤ Submodule.span ℂ {ψ | ∃ φ ∈ V, IsHeckeEigenfunctionAt Sg x φ ∧ ∃ g : RamanujanSelberg.G k r, ψ = fun a => φ (a * g)} →
  (∀ φ ∈ V, ∀ i, Continuous (Ψ i φ)) →
  (∀ φ ∈ V, ∀ i (g : RamanujanSelberg.G k r), Ψ i (fun a => φ (a * g)) = fun a => Ψ i φ (a * g)) →
  (∀ φ ∈ V, ∀ i β, IsAdelicTestFunction₂ Sg β → Z.R β φ ∈ V → Ψ i (Z.R β φ) = Z.R β (Ψ i φ)) →
  ∀ φ ∈ V, ∀ i l, Ψ i (der l φ) = der l (Ψ i φ)

def EquivariantDerivOfUnimodular : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → EquivariantMapCommutesDerivatives
end ArtinGalois.AutomorphicHeckeAnalysis.Hd
