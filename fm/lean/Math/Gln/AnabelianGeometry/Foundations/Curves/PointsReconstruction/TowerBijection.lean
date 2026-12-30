import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part02

noncomputable section
namespace PadicSections
namespace G

abbrev APl (F : Type) [Field F] : Type := {V : ValuationSubring F // V ≠ ⊤}

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def ALevOut (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (H : Subgroup (Gal ka₂ K₂ l))
    (b : APl (FixedFieldInfDelta H) ≃ APl (FixedFieldInfDelta (partner al H))) (u : (ZMod l)ˣ) : Prop :=
  ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)),
    PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 (f : M ka₂ K₂ l) (f' : M ka₁ K₁ l) →
    ∀ (V : APl (FixedFieldInfDelta H)) (m m' : ℤ), HasOrderAtValuationSubring V.1 f m → HasOrderAtValuationSubring (b V).1 f' m' →
      (m' : ZMod l) = (u : ZMod l) * m

def LevelPlaceBijection : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → GeometricKummerRelationProps al z z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∃ (b : APl (FixedFieldInfDelta H) ≃ APl (FixedFieldInfDelta (partner al H))) (u : (ZMod l)ˣ), ALevOut al z z' H b u

def PicTorsionCardAgrees : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → GeometricKummerRelationProps al z z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      valuationPicZeroTorsionCard (FixedFieldInfDelta H) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al H)) l

def PlaceBijectionsUniqueCompatible : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → GeometricKummerRelationProps al z z' →
    (∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∃ (b : APl (FixedFieldInfDelta H) ≃ APl (FixedFieldInfDelta (partner al H))) (u : (ZMod l)ˣ), ALevOut al z z' H b u) →
    (∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      valuationPicZeroTorsionCard (FixedFieldInfDelta H) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al H)) l) →
    ∃ be, PlaceMatchingProps al z z' be

theorem levelwiseSecondStep_of (h1 : LevelPlaceBijection) (h2 : PicTorsionCardAgrees) (h3 : PlaceBijectionsUniqueCompatible) : LevelwiseSecondStep := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al z z' hH hK
  exact h3 l ka₁ ka₂ K₁ K₂ al z z' hH hK (h1 l ka₁ ka₂ K₁ K₂ al z z' hH hK)
    (h2 l ka₁ ka₂ K₁ K₂ al z z' hH hK)

end G
end PadicSections
end
