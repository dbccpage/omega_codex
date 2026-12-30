import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.WhittakerFunctional
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
namespace ArtinGalois.AdelicMeasuresSpectralDensities
def Unimod : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : Fix k r),
  Z.μ.IsMulRightInvariant ∧ Z.μ.IsInvInvariant ∧ Z.μU.IsMulRightInvariant ∧ Z.μU.IsInvInvariant
def PsiLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : Fix k r),
  (∀ w, Continuous (Z.ψl w) ∧ Z.ψl w ≠ 1) ∧ ∃ S₀ : Finset (RamanujanSelberg.Pl k), ∀ Sg, S₀ ⊆ Sg → Z.Unr Sg
def UnimodularityClaim : Prop := Unimod
def LocalAdditiveCharacterClaim : Prop := PsiLoc
end ArtinGalois.AdelicMeasuresSpectralDensities
