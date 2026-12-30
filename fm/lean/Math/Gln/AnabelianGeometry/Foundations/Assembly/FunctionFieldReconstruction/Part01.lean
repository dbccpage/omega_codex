import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.PointsRanksFieldMaps

namespace PadicSections
namespace G

def ProLReconstructionHypotheses (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) : Prop :=
  l.Prime ∧ (l : ka₁) ≠ 0 ∧ (l : ka₂) ≠ 0 ∧ Nat.card ka₁ = Nat.card ka₂ ∧
    B.IsFunField ka₁ K₁ ∧ B.IsFunField ka₂ K₂ ∧
    ∀ (g : Gal ka₂ K₂ l) (j : ℕ), j ≤ 1 → (ActsAs ka₂ K₂ l g j ↔ ActsAs ka₁ K₁ l (al g) j)

def ReconstructionFirstStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l),
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ∃ z z', KummerRelationProps al z z'

def ReconstructionSecondStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → KummerRelationProps al z z' → ∃ be, PlaceMatchingProps al z z' be

def ReconstructionCharTwoThirdStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    KummerRelationProps al z z' → PlaceMatchingProps al z z' be → KummerCoverTwoRankEq al

def ReconstructionCharTwoFourthStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    KummerRelationProps al z z' → PlaceMatchingProps al z z' be → KummerCoverTwoRankEq al → KeepsPrincipalDivisors al be

def ReconstructionFifthStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → KummerRelationProps al z z' → PlaceMatchingProps al z z' be →
    KeepsPrincipalDivisors al be → LevelFieldMaps al be

def ReconstructionFinalStep : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → PlaceMatchingProps al z z' be → LevelFieldMaps al be →
    ∃ th : M ka₂ K₂ l ≃+* M ka₁ K₁ l,
      ∀ (g : Gal ka₂ K₂ l) (x : M ka₂ K₂ l), al g (th x) = th (g x)

theorem odd_prime_cast_ne_zero_of_charTwo (F : Type) [Field F] [CharP F 2] (l : ℕ) (hl : l.Prime) (h2 : l ≠ 2) :
    (l : F) ≠ 0 := by
  intro h
  have h' : 2 ∣ l := (CharP.cast_eq_zero_iff F 2 l).1 h
  exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).1 h').symm

end G

theorem proLAnabelianCharTwo_of_reconstruction_steps (hK : G.ReconstructionFirstStep) (hA : G.ReconstructionSecondStep) (hB : G.ReconstructionCharTwoThirdStep) (hL : G.ReconstructionCharTwoFourthStep)
    (hG : G.ReconstructionFifthStep) (hE : G.ReconstructionFinalStep) : ProLAnabelianCharTwo := by
  intro l hl h2 ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ hq hF₁ hF₂ al hal
  have hH : G.ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al :=
    ⟨hl, G.odd_prime_cast_ne_zero_of_charTwo ka₁ l hl h2, G.odd_prime_cast_ne_zero_of_charTwo ka₂ l hl h2, hq, hF₁, hF₂, hal⟩
  obtain ⟨z, z', hk⟩ := hK l ka₁ ka₂ K₁ K₂ al hH
  obtain ⟨be, ha⟩ := hA l ka₁ ka₂ K₁ K₂ al z z' hH hk
  have hb := hB l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha
  have hll := hL l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha hb
  have hg := hG l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha hll
  exact hE l ka₁ ka₂ K₁ K₂ al z z' be hH ha hg

end PadicSections
