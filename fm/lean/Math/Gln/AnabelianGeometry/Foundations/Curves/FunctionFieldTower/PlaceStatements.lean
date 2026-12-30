import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationWithUnits
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def TPicLeaf : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
    (∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V) →
    ∀ n : ℕ, valuationPicZeroTorsionCard F n = Nat.card (picTors k F n)

def TTransLeaf : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ),
    IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ V W : ValuationSubring (M ka K l), restrictValuationSubring (FixedFieldInfDelta H) V = restrictValuationSubring (FixedFieldInfDelta H) W →
        ∃ g ∈ H ⊓ Delta ka K l, galoisImageValuationSubring g V = W

def TStepLeaf : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ), l.Prime →
    (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ (y : M ka K l) (h : FixedFieldInfDelta H), y ^ l = (h : M ka K l) →
        (¬ ∃ c : FixedFieldInfDelta H, c ^ l = h) →
        IsOpenSub (stabIn H y) ∧
        FixedFieldInfDelta (stabIn H y) = IntermediateField.adjoin K ((FixedFieldInfDelta H : Set (M ka K l)) ∪ {y}) ∧
        ∀ z : M ka K l, IsPrimitiveRoot z l → ∃ ta ∈ H ⊓ Delta ka K l, ta y = z * y

def TStepPartLeaf : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ (h : FixedFieldInfDelta H) (h' : FixedFieldInfDelta (partner al H)), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 h h' →
      ∀ (y : M ka₂ K₂ l) (y' : M ka₁ K₁ l), y ^ l = (h : M ka₂ K₂ l) →
        y' ^ l = (h' : M ka₁ K₁ l) →
        FixedFieldInfDelta (partner al (stabIn H y)) = FixedFieldInfDelta (stabIn (partner al H) y')

def TBetaLeaf : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l)),
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → IsOpenSub (partner al H) →
    ∀ (k k' : Type) [Field k] [Field k'] [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))],
      TIsConst H k → TIsConst (partner al H) k' →
      ∃ β : HPlace k (FixedFieldInfDelta H) ≃ HPlace k' (FixedFieldInfDelta (partner al H)),
        ∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace k (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)

end G
end PadicSections

end
