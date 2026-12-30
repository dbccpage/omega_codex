import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation

noncomputable section

namespace PadicSections
namespace G

section Kum
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def IsGeometricLevel {ka K : Type} [Finite ka] [Field K] {l : ℕ} (S : Subgroup (Gal ka K l)) : Prop :=
  ∃ H, IsOpenSub H ∧ S = H ⊓ Delta ka K l

def GeometricKummerRelationProps (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l) :
    Prop :=
  IsPrimitiveRootSystem l z ∧ IsPrimitiveRootSystem l z' ∧
  ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    (∀ f ∈ Fix S, f ≠ 0 → ∃ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ f' ∈ Fix (partner al S), f' ≠ 0 → ∃ f ∈ Fix S, PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ f₁ f₂ f₁' f₂', PrimePowerKummerRelation al z z' S a f₁ f₁' → PrimePowerKummerRelation al z z' S a f₂ f₂' →
      PrimePowerKummerRelation al z z' S a (f₁ * f₂) (f₁' * f₂')) ∧
    (∀ f ∈ Fix S, ∀ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f' →
      ((∃ c ∈ Fix S, c ^ (l ^ a) = f) ↔ (∃ c' ∈ Fix (partner al S), c' ^ (l ^ a) = f'))) ∧
    (∀ f f', PrimePowerKummerRelation al z z' S (a + 1) f f' → PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ ga : Gal ka₂ K₂ l, ActsAs ka₂ K₂ l ga 1 → conjSub ga S = S → ∀ f f',
      PrimePowerKummerRelation al z z' S a f f' → PrimePowerKummerRelation al z z' S a (ga f) (al ga f'))

end Kum

end G
end PadicSections

end
