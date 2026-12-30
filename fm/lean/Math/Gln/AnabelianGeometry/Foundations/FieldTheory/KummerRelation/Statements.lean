import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationOnLevels

namespace PadicSections
namespace G

def KummerRelationTotalSecondToFirst : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    ∀ f ∈ Fix S, f ≠ 0 →
      ∃ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f'

def KummerRelationTotalFirstToSecond : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    ∀ f' ∈ Fix (partner al S), f' ≠ 0 →
      ∃ f ∈ Fix S, PrimePowerKummerRelation al z z' S a f f'

def KummerRelationMul : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    ∀ f₁ ∈ Fix S, ∀ f₂ ∈ Fix S, ∀ f₁' f₂',
      PrimePowerKummerRelation al z z' S a f₁ f₁' → PrimePowerKummerRelation al z z' S a f₂ f₂' →
        PrimePowerKummerRelation al z z' S a (f₁ * f₂) (f₁' * f₂')

def KummerRelationPow : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    ∀ f ∈ Fix S, ∀ f' ∈ Fix (partner al S),
      PrimePowerKummerRelation al z z' S a f f' →
        ((∃ c ∈ Fix S, c ^ (l ^ a) = f) ↔
          (∃ c' ∈ Fix (partner al S), c' ^ (l ^ a) = f'))

def KummerRelationLevelDescent : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    ∀ f f', PrimePowerKummerRelation al z z' S (a + 1) f f' →
      PrimePowerKummerRelation al z z' S a f f'

def KummerRelationEquivariant : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    ∀ (ga : Gal ka₂ K₂ l), ∀ f ∈ Fix S, ∀ f', PrimePowerKummerRelation al z z' S a f f' →
      PrimePowerKummerRelation al z z' (conjSub ga S) a (ga f) (al ga f')

def MaxProLIsGalois : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], IsGalois K (M ka K l)

def MaxProLIsDivisible : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → ∀ (f : M ka K l) (a : ℕ), ∃ y : M ka K l, y ^ (l ^ a) = f

def CyclotomicCharacterPreserved : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (n : ℕ), 1 ≤ n → ∀ (g : Gal ka₂ K₂ l) (e : ℕ),
      (∀ ζ : M ka₂ K₂ l, ζ ^ n = 1 → g ζ = ζ ^ e) ↔ (∀ ζ : M ka₁ K₁ l, ζ ^ n = 1 → al g ζ = ζ ^ e)

def MaxProLCompatibleRootsOfUnityExist : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → ∃ z : ℕ → M ka K l, IsPrimitiveRootSystem l z

def KummerRelationProperties {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l) : Prop :=
  IsPrimitiveRootSystem l z ∧ IsPrimitiveRootSystem l z' ∧
  ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    (∀ f ∈ Fix S, f ≠ 0 → ∃ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ f' ∈ Fix (partner al S), f' ≠ 0 → ∃ f ∈ Fix S, PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ f₁ ∈ Fix S, ∀ f₂ ∈ Fix S, ∀ f₁' f₂',
      PrimePowerKummerRelation al z z' S a f₁ f₁' → PrimePowerKummerRelation al z z' S a f₂ f₂' →
        PrimePowerKummerRelation al z z' S a (f₁ * f₂) (f₁' * f₂')) ∧
    (∀ f ∈ Fix S, ∀ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f' →
      ((∃ c ∈ Fix S, c ^ (l ^ a) = f) ↔ (∃ c' ∈ Fix (partner al S), c' ^ (l ^ a) = f'))) ∧
    (∀ f f', PrimePowerKummerRelation al z z' S (a + 1) f f' → PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ (ga : Gal ka₂ K₂ l), ∀ f ∈ Fix S, ∀ f', PrimePowerKummerRelation al z z' S a f f' →
      PrimePowerKummerRelation al z z' (conjSub ga S) a (ga f) (al ga f'))

def KummerRelationWithRootsExists : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l),
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ∃ z z', KummerRelationProperties al z z'

theorem kummerRelationWithRootsExists_of (hR : MaxProLCompatibleRootsOfUnityExist) (hE : KummerRelationTotalSecondToFirst) (hE' : KummerRelationTotalFirstToSecond) (hM : KummerRelationMul) (hP : KummerRelationPow)
    (hL : KummerRelationLevelDescent) (hC : KummerRelationEquivariant) : KummerRelationWithRootsExists := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al hH
  obtain ⟨z, hz⟩ := hR l ka₂ K₂ hH.1 hH.2.2.1
  obtain ⟨z', hz'⟩ := hR l ka₁ K₁ hH.1 hH.2.1
  refine ⟨z, z', hz, hz', fun S hS a => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hE l ka₁ ka₂ K₁ K₂ al hH z z' hz hz' S hS a
  · exact hE' l ka₁ ka₂ K₁ K₂ al hH z z' hz hz' S hS a
  · exact hM l ka₁ ka₂ K₁ K₂ al hH z z' hz hz' S hS a
  · exact hP l ka₁ ka₂ K₁ K₂ al hH z z' hz hz' S hS a
  · exact hL l ka₁ ka₂ K₁ K₂ al hH z z' hz hz' S hS a
  · exact hC l ka₁ ka₂ K₁ K₂ al hH z z' hz hz' S hS a

end G
end PadicSections
