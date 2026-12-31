import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.PointsRanksFieldMaps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationOnLevels
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01

namespace PadicSections
namespace G

def LevelwiseFirstStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l),
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ∃ z z', GeometricKummerRelationProps al z z'

def LevelwiseSecondStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → GeometricKummerRelationProps al z z' → ∃ be, PlaceMatchingProps al z z' be

def LevelwiseCharTwoThirdStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    GeometricKummerRelationProps al z z' → PlaceMatchingProps al z z' be → KummerCoverTwoRankEq al

def LevelwiseCharTwoFourthStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    GeometricKummerRelationProps al z z' → PlaceMatchingProps al z z' be → KummerCoverTwoRankEq al → KeepsPrincipalDivisors al be

def LevelwiseOddPrimeFifthStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → l ≠ 2 → GeometricKummerRelationProps al z z' → PlaceMatchingProps al z z' be →
    KeepsPrincipalDivisors al be → LevelFieldMaps al be

end G

theorem proLAnabelianCharTwo_of_levelwise_steps (hK : G.LevelwiseFirstStep) (hA : G.LevelwiseSecondStep) (hB : G.LevelwiseCharTwoThirdStep) (hL : G.LevelwiseCharTwoFourthStep)
    (hG : G.LevelwiseOddPrimeFifthStep) (hE : G.ReconstructionFinalStep) : ProLAnabelianCharTwo := by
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
