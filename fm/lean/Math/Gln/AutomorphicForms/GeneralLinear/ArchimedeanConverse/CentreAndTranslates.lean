import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.UnramifiedAdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

def WhittakerCentreAndRightTranslates : Prop := ∀ (n : ℕ) (c : ℝ) (L : List CharacterEntry), c ≠ 0 → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, WCc c (Wf volume c L f) ∧ ∀ x : GL (Fin n) ℝ, (fun y => f (y * x)) ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L ∧
  ∀ g, Wf volume c L f (g * x) = Wf volume c L (fun y => f (y * x)) g
def TwistedWeightSeriesSummable : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) u u' a (sh shT ω : G k (m + 1) → ℂ) a₁ (m₀ : G k m →₀ ℂ) x₀ h₁ (b : Fin m → Ad k) w, IsUnramifiedCharacterOff (1 : k) S → u ∉ S → u' ∉ S → u ≠ u' →
  Spl S u u' a sh shT ω → IsWhittakerTypeWeight S 1 a₁ → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → (∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y) → IsTrivialOffPlaces (insert u (insert u' S)) x₀ → IsTrivialOffPlaces (insert u (insert u' S)) h₁ → ∀ g : G k (m + 1),
  Summable fun γ : RationalUnipotentCosets k m => WhittakerProduct₂ w shT (uh (rat γ.out) * g) * mirabolicTwistedWeight (aT a₁ ω m₀ x₀) h₁ b (rat γ.out)

end GeneralLinearForms.ArchimedeanConverse
