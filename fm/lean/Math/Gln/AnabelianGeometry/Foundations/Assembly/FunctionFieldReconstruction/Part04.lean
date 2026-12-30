import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.OrdinarityOverConstants
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01

namespace PadicSections
namespace G

def VariantFirstStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l),
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ∃ z z', ConjKummerRelationProps al z z'

def VariantSecondStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → ∃ be, LevelwisePlaceMatchingProps al z z' be

def VariantCharTwoThirdStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be → OrdinarityMatchedOnPlaces al z z'

def VariantCharTwoFourthStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be → OrdinarityMatchedOnPlaces al z z' → KeepsPrincipalDivisors al be

def VariantOddPrimeFifthStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → l ≠ 2 → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    KeepsPrincipalDivisors al be → LevelFieldMaps al be

def VariantFinalStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be → LevelFieldMaps al be →
    ∃ th : M ka₂ K₂ l ≃+* M ka₁ K₁ l,
      ∀ (g : Gal ka₂ K₂ l) (x : M ka₂ K₂ l), al g (th x) = th (g x)

end G

theorem proLAnabelianCharTwo_of_variant_steps (hK : G.VariantFirstStep) (hA : G.VariantSecondStep) (hB : G.VariantCharTwoThirdStep) (hL : G.VariantCharTwoFourthStep)
    (hG : G.VariantOddPrimeFifthStep) (hE : G.VariantFinalStep) : ProLAnabelianCharTwo := by
  intro l hl h2 ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ hq hF₁ hF₂ al hal
  have hH : G.ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al :=
    ⟨hl, G.odd_prime_cast_ne_zero_of_charTwo ka₁ l hl h2, G.odd_prime_cast_ne_zero_of_charTwo ka₂ l hl h2, hq, hF₁, hF₂, hal⟩
  obtain ⟨z, z', hk⟩ := hK l ka₁ ka₂ K₁ K₂ al hH
  obtain ⟨be, ha⟩ := hA l ka₁ ka₂ K₁ K₂ al z z' hH hk
  have hb := hB l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha
  have hll := hL l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha hb
  have hg := hG l ka₁ ka₂ K₁ K₂ al z z' be hH h2 hk ha hll
  exact hE l ka₁ ka₂ K₁ K₂ al z z' be hH ha hg

end PadicSections
