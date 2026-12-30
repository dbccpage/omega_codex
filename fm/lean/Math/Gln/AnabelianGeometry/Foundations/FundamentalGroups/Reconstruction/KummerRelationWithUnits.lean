import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.PointsRanksFieldMaps

noncomputable section

namespace PadicSections
namespace G

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def IsOpenInfGeometric {ka K : Type} [Finite ka] [Field K] {l : ℕ} (S : Subgroup (Gal ka K l)) : Prop :=
  ∃ H, IsOpenSub H ∧ S = H ⊓ Delta ka K l

def LevelwiseKummerRelationProps (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l) :
    Prop :=
  IsPrimitiveRootSystem l z ∧ IsPrimitiveRootSystem l z' ∧
  ∀ S : Subgroup (Gal ka₂ K₂ l), IsOpenInfGeometric S → ∀ a : ℕ,
    (∀ f ∈ Fix S, f ≠ 0 → ∃ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ f' ∈ Fix (partner al S), f' ≠ 0 → ∃ f ∈ Fix S, PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ f₁ ∈ Fix S, ∀ f₂ ∈ Fix S, ∀ f₁' ∈ Fix (partner al S), ∀ f₂' ∈ Fix (partner al S),
      PrimePowerKummerRelation al z z' S a f₁ f₁' → PrimePowerKummerRelation al z z' S a f₂ f₂' →
        PrimePowerKummerRelation al z z' S a (f₁ * f₂) (f₁' * f₂')) ∧
    (∀ f ∈ Fix S, ∀ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f' →
      ((∃ c ∈ Fix S, c ^ (l ^ a) = f) ↔ (∃ c' ∈ Fix (partner al S), c' ^ (l ^ a) = f'))) ∧
    (∀ f f', PrimePowerKummerRelation al z z' S (a + 1) f f' → PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ (ga : Gal ka₂ K₂ l) f f', PrimePowerKummerRelation al z z' S a f f' →
      PrimePowerKummerRelation al z z' (conjSub ga S) a (ga f) (al ga f'))

def LevelwisePlaceMatchingProps (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l)) : Prop :=
  be ⊤ = ⊤ ∧
  (∀ (g : Gal ka₂ K₂ l) V, be (galoisImageValuationSubring g V) = galoisImageValuationSubring (al g) (be V)) ∧
  (∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ V W,
    restrictValuationSubring (FixedFieldInfDelta H) V = restrictValuationSubring (FixedFieldInfDelta H) W ↔
      restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V) = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be W)) ∧
  (∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    valuationPicZeroTorsionCard (FixedFieldInfDelta H) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al H)) l) ∧
  ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∃ u : (ZMod l)ˣ,
    ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 f f' →
      ∀ V, V ≠ ⊤ → ∀ m m' : ℤ, HasOrderAtValuationSubring (restrictValuationSubring (FixedFieldInfDelta H) V) f m →
        HasOrderAtValuationSubring (restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) f' m' → (m' : ZMod l) = (u : ZMod l) * m

end G
end PadicSections

end
