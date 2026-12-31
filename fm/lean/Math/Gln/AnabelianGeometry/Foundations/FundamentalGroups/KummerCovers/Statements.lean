import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.PlaceBijectionOpenSubgroups
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationConjugation

namespace PadicSections
namespace G

open PadicSections.B

def KummerCoverRamificationIndex : Prop :=
  ∀ (k F F₁ : Type) [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]
    [IsScalarTower k F F₁] [IsAlgClosed k], IsFunField k F → IsFunField k F₁ →
    ∀ l : ℕ, l.Prime → Module.finrank F F₁ = l →
    ∀ (f : F) (y : F₁), f ≠ 0 → y ^ l = algebraMap F F₁ f →
    ∀ (V : HPlace k F) (W : HPlace k F₁), PlaceLiesOver₂ W V →
    ∀ (t : F) (t₁ : F₁), IsUnif V t → IsUnif W t₁ →
    ∀ m : ℤ, ¬ (l : ℤ) ∣ m → V.1.valuation f = V.1.valuation t ^ m →
      W.1.valuation (algebraMap F F₁ t) = W.1.valuation t₁ ^ (l : ℤ)

def KummerRootOrderEqCoeff : Prop :=
  ∀ (k F F₁ : Type) [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]
    [IsScalarTower k F F₁] [IsAlgClosed k], IsFunField k F → IsFunField k F₁ →
    ∀ l : ℕ, l.Prime → Module.finrank F F₁ = l →
    ∀ (f : F) (y : F₁), f ≠ 0 → y ^ l = algebraMap F F₁ f →
    ∀ E : HDiv k F, IsDivOf k F f E → IsReducedDivisor E →
    ∀ (V : HPlace k F) (W : HPlace k F₁), PlaceLiesOver₂ W V → ∀ t₁ : F₁, IsUnif W t₁ →
      W.1.valuation y = W.1.valuation t₁ ^ E V

def PlaceLiesOverPlace : Prop :=
  ∀ (k F F₁ : Type) [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]
    [IsScalarTower k F F₁], FiniteDimensional F F₁ →
    ∀ W : HPlace k F₁, ∃ V : HPlace k F, PlaceLiesOver₂ W V

def KummerRootInPartnerCover : Prop :=
  ∀ (k F F₁ k' F' F₁' : Type) [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁]
    [Algebra k F₁] [IsScalarTower k F F₁] [Field k'] [Field F'] [Field F₁'] [Algebra k' F']
    [Algebra F' F₁'] [Algebra k' F₁'] [IsScalarTower k' F' F₁'] [IsAlgClosed k] [IsAlgClosed k'],
    IsFunField k F → IsFunField k F₁ → IsFunField k' F' → IsFunField k' F₁' →
    ∀ l : ℕ, l.Prime → (l : k) ≠ 0 → (l : k') ≠ 0 →
    Module.finrank F F₁ = l → Module.finrank F' F₁' = l →
    ∀ (be : HPlace k F ≃ HPlace k' F') (be₁ : HPlace k F₁ ≃ HPlace k' F₁'),
    (∀ (V : HPlace k F) (W : HPlace k F₁), PlaceLiesOver₂ W V ↔ PlaceLiesOver₂ (be₁ W) (be V)) →
    (∀ D : HDiv k F₁, D ∈ Prin k F₁ ↔ DivisorPushforward be₁ D ∈ Prin k' F₁') →
    ∀ (h : F) (E : HDiv k F), h ≠ 0 → IsDivOf k F h E → IsReducedDivisor E →
    ∀ y : F₁, y ^ l = algebraMap F F₁ h →
    ∀ h' : F', IsDivOf k' F' h' (DivisorPushforward be E) →
    ∀ (h'' : F') (D'' : HDiv k' F'), h'' ≠ 0 → IsDivOf k' F' h'' D'' →
      (∀ V : HPlace k F, E V ≠ 0 → ¬ (l : ℤ) ∣ D'' (be V)) →
    ∀ y'' : F₁', y'' ^ l = algebraMap F' F₁' h'' →
      ∃ y' : F₁', y' ^ l = algebraMap F' F₁' h'

def KummerPartnerMemCompositum : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ h : FixedFieldInfDelta H, h ≠ 0 →
      ∃ h'' : FixedFieldInfDelta (partner al H), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 h h''

def KummerPartnerOrdersCorrespond : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), TLeaves → ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ bH, PlaceBijectionCompatible al be H bH →
    ∀ (h : FixedFieldInfDelta H) (h'' : FixedFieldInfDelta (partner al H)), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 h h'' →
    ∀ (E : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H))
      (D'' : HDiv (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H))),
      IsDivOf _ _ h E → IsDivOf _ _ h'' D'' →
      ∀ V, ¬ (l : ℤ) ∣ E V → ¬ (l : ℤ) ∣ D'' (bH V)

def PlacesOverCorrespond : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), TLeaves → ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H S : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → IsOpenSub S → ∀ bH, PlaceBijectionCompatible al be H bH →
    ∀ (hle : FixedFieldInfDelta H ≤ FixedFieldInfDelta S) (hle' : FixedFieldInfDelta (partner al H) ≤ FixedFieldInfDelta (partner al S)),
    letI : Algebra (FixedFieldInfDelta H) (FixedFieldInfDelta S) := (IntermediateField.inclusion hle).toAlgebra
    letI : Algebra (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta S) :=
      ((algebraMap (FixedFieldInfDelta H) (FixedFieldInfDelta S)).comp (algebraMap (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H))).toAlgebra
    letI : Algebra (FixedFieldInfDelta (partner al H)) (FixedFieldInfDelta (partner al S)) :=
      (IntermediateField.inclusion hle').toAlgebra
    letI : Algebra (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al S)) :=
      ((algebraMap (FixedFieldInfDelta (partner al H)) (FixedFieldInfDelta (partner al S))).comp
        (algebraMap (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)))).toAlgebra
    ∀ be₁ : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta S) ≃
        HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al S)),
      PlaceBijectionCompatibleOver al be S be₁ →
      ∀ (V : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)) (W : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta S)),
        PlaceLiesOver₂ W V ↔ PlaceLiesOver₂ (be₁ W) (bH V)

end G
end PadicSections
