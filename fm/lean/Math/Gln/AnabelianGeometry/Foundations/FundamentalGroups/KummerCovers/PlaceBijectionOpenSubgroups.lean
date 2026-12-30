import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.PlaceMatching

namespace PadicSections
namespace G

open PadicSections.B

section GGen

variable {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] {l : ℕ}

def PlaceBijectionCompatibleOver (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l))
    (H : Subgroup (Gal ka₂ K₂ l)) {k k' : Type} [Field k] [Field k'] [Algebra k (FixedFieldInfDelta H)]
    [Algebra k' (FixedFieldInfDelta (partner al H))]
    (bH : HPlace k (FixedFieldInfDelta H) ≃ HPlace k' (FixedFieldInfDelta (partner al H))) : Prop :=
  ∀ V : ValuationSubring (M ka₂ K₂ l), V ≠ ⊤ → ∃ W : HPlace k (FixedFieldInfDelta H),
    (∀ x : FixedFieldInfDelta H, (x : M ka₂ K₂ l) ∈ V ↔ x ∈ W.1) ∧
    ∀ x' : FixedFieldInfDelta (partner al H), (x' : M ka₁ K₁ l) ∈ be V ↔ x' ∈ (bH W).1

end GGen

def GBijGen : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), TLeaves → ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ (k k' : Type) [Field k] [Field k']
      [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))], TIsConst H k →
      TIsConst (partner al H) k' →
      ∃ bH : HPlace k (FixedFieldInfDelta H) ≃ HPlace k' (FixedFieldInfDelta (partner al H)), PlaceBijectionCompatibleOver al be H bH

def PrincipalDivisorsOpenSubgroup : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), TLeaves → ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be → KeepsPrincipalDivisors al be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ (k k' : Type) [Field k] [Field k']
      [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))], TIsConst H k →
      TIsConst (partner al H) k' →
      ∀ bH : HPlace k (FixedFieldInfDelta H) ≃ HPlace k' (FixedFieldInfDelta (partner al H)), PlaceBijectionCompatibleOver al be H bH →
      ∀ D, D ∈ Prin k (FixedFieldInfDelta H) ↔ DivisorPushforward bH D ∈ Prin k' (FixedFieldInfDelta (partner al H))

theorem gGen_bij (hB : GBijGen) (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁]
    [Field ka₂] [Finite ka₂] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be) (hT : TLeaves) (hH : ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al)
    (hA : LevelwisePlaceMatchingProps al z z' be) (H : Subgroup (Gal ka₂ K₂ l)) (hO : IsOpenSub H) (_ : H.Normal) :
    ∃ bH, PlaceBijectionCompatible al be H bH :=
  hB l ka₁ ka₂ K₁ K₂ al z z' be hT hH hA H hO _ _ (tIsConst_towerFieldConstants hT H)
    (tIsConst_towerFieldConstants hT (partner al H))

theorem mem_prin_iff_divisorPushforward_mem_prin (hP : PrincipalDivisorsOpenSubgroup) (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁]
    [Field ka₂] [Finite ka₂] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be) (hT : TLeaves) (hH : ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al)
    (hA : LevelwisePlaceMatchingProps al z z' be) (hL : KeepsPrincipalDivisors al be) (H : Subgroup (Gal ka₂ K₂ l))
    (hO : IsOpenSub H) (_ : H.Normal) (bH) (hc : PlaceBijectionCompatible al be H bH) (D) :
    D ∈ Prin (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ↔
      DivisorPushforward bH D ∈ Prin (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)) :=
  hP l ka₁ ka₂ K₁ K₂ al z z' be hT hH hA hL H hO _ _ (tIsConst_towerFieldConstants hT H)
    (tIsConst_towerFieldConstants hT (partner al H)) bH hc D

end G
end PadicSections
