import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.Defs
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.ExactConstantsStatements
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def KummerStepAdjoinRoot : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ), l.Prime →
    (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ (j : ℕ) (y : M ka K l) (h : FixedFieldInfDelta H), y ^ (l ^ j) = (h : M ka K l) →
        FixedFieldInfDelta (stabIn H y) = IntermediateField.adjoin K ((FixedFieldInfDelta H : Set (M ka K l)) ∪ {y})

def KummerStepPartnerExists : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ (j u : ℕ), ¬ (l : ℤ) ∣ u →
      ∀ (h : FixedFieldInfDelta H) (h' : FixedFieldInfDelta (partner al H)),
        PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) j (h : M ka₂ K₂ l)
          ((h' ^ u : FixedFieldInfDelta (partner al H)) : M ka₁ K₁ l) →
      ∀ y : M ka₂ K₂ l, y ^ (l ^ j) = (h : M ka₂ K₂ l) →
        ∃ y' : M ka₁ K₁ l, y' ^ (l ^ j) = (h' : M ka₁ K₁ l) ∧
          FixedFieldInfDelta (partner al (stabIn H y)) = FixedFieldInfDelta (stabIn (partner al H) y')

def MatchedLevelsEqualGenus : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (k k' : Type) [Field k] [Field k'] [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))],
      TIsConst H k → TIsConst (partner al H) k' →
        ∃ g : ℤ, HasRiemannRochGenus k (FixedFieldInfDelta H) g ∧ HasRiemannRochGenus k' (FixedFieldInfDelta (partner al H)) g

def KummerRootDivisor₂ : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (l j m : ℕ) (h : F) (A B : HDiv k F), IsPrimeDegreePair l A B m → IsDivOf k F h (A - B) →
      ((l ^ j : ℕ) : k) ≠ 0 → ∀ C : KummerCover k F (l ^ j) h,
        ∃ Z B₀ : HDiv k C.E, IsDivOf k C.E C.y (Z - B₀) ∧ 0 ≤ Z ∧ (∀ V, Z V = 0 ∨ B₀ V = 0) ∧
          (∀ V, B₀ V = 0 ∨ B₀ V = 1) ∧ B₀ ≠ 0 ∧ B₀.deg = m

def MobiusDivisorImageDegree : Prop :=
  ∀ (k E k' E' : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [Field k']
    [IsAlgClosed k'] [Field E'] [Algebra k' E'], IsFunField k E → IsFunField k' E' →
    ∀ (β₁ : HPlace k E ≃ HPlace k' E') (y : E) (Z B₀ : HDiv k E) (m : ℕ),
      IsDivOf k E y (Z - B₀) → 0 ≤ Z → (∀ V, Z V = 0 ∨ B₀ V = 0) → 0 ≤ B₀ → B₀.deg = m →
      1 ≤ m → ∀ c c' : k, c ≠ c' → ∀ D : HDiv k E,
        IsDivOf k E ((y - algebraMap k E c) / (y - algebraMap k E c')) D →
        divisorEquivOfPlaceEquiv β₁ D ∈ Prin k' E' → ∃ z : E', FunctionFieldElementDegree k' E' z = m

end G
end PadicSections

end
