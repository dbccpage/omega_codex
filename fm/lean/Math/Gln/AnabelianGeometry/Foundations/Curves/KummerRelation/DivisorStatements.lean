import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.DivisorCongruence

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

def KummerRelKeepsOrderDivisibility : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (k k' : Type) [Field k] [Field k'] [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))],
      TIsConst H k → TIsConst (partner al H) k' →
      ∀ β : HPlace k (FixedFieldInfDelta H) ≃ HPlace k' (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace k (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∀ a j : ℕ, j ≤ a → ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)),
          PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) a (f : M ka₂ K₂ l) (f' : M ka₁ K₁ l) →
          ∀ (D : HDiv k (FixedFieldInfDelta H)) (D' : HDiv k' (FixedFieldInfDelta (partner al H))) (P : HPlace k (FixedFieldInfDelta H)),
            IsDivOf k (FixedFieldInfDelta H) f D → IsDivOf k' (FixedFieldInfDelta (partner al H)) f' D' →
              ((((l ^ j : ℕ) : ℤ) ∣ D P) ↔ (((l ^ j : ℕ) : ℤ) ∣ D' (β P)))

def DivisorCongruenceUnit : Prop :=
  ∀ (l a : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'], l.Prime → ∀ (β : HPlace k F ≃ HPlace k' F') (R : F → F' → Prop),
    (∀ f f', R f f' → f ≠ 0 ∧ f' ≠ 0) → (∀ f : F, f ≠ 0 → ∃ f', R f f') →
    (∀ f f' g g', R f f' → R g g' → R (f * g) (f' * g')) → (∀ f f', R f f' → R f⁻¹ f'⁻¹) →
    (∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) → (∀ f' : F', f' ≠ 0 → ∃ D', IsDivOf k' F' f' D') →
    (∀ f (D E : HDiv k F), IsDivOf k F f D → IsDivOf k F f E → D = E) →
    (∀ f' (D' E' : HDiv k' F'), IsDivOf k' F' f' D' → IsDivOf k' F' f' E' → D' = E') →
    (∀ f D, f ≠ 0 → IsDivOf k F f D → D.sum (fun _ m => m) = 0) →
    (∀ f' D', f' ≠ 0 → IsDivOf k' F' f' D' → D'.sum (fun _ m => m) = 0) →
    (∀ x x₀ : HPlace k F, ∃ (f : F) (D E : HDiv k F), f ≠ 0 ∧ IsDivOf k F f D ∧
      D = Finsupp.single x 1 - Finsupp.single x₀ 1 + ((l ^ a : ℕ) : ℤ) • E) →
    (∀ j, j ≤ a → ∀ f f' (D : HDiv k F) (D' : HDiv k' F') (P : HPlace k F), R f f' →
      IsDivOf k F f D → IsDivOf k' F' f' D' →
        ((((l ^ j : ℕ) : ℤ) ∣ D P) ↔ (((l ^ j : ℕ) : ℤ) ∣ D' (β P)))) →
    ∃ u : ℕ, ¬ (l : ℤ) ∣ u ∧ ∀ f f' (D : HDiv k F) (D' : HDiv k' F'), R f f' →
      IsDivOf k F f D → IsDivOf k' F' f' D' → ∀ P : HPlace k F,
        ((l ^ a : ℕ) : ℤ) ∣ D' (β P) - (u : ℤ) * D P

def ConstantExtDivisorProperties : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → l.Prime → (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (Gal ka K l),
    IsOpenSub H → ∀ (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)], TIsConst H k →
      (∀ f : FixedFieldInfDelta H, f ≠ 0 → ∃ D, IsDivOf k (FixedFieldInfDelta H) f D) ∧
      (∀ f (D E : HDiv k (FixedFieldInfDelta H)), IsDivOf k (FixedFieldInfDelta H) f D → IsDivOf k (FixedFieldInfDelta H) f E → D = E) ∧
      (∀ f D, f ≠ 0 → IsDivOf k (FixedFieldInfDelta H) f D → D.sum (fun _ m => m) = 0) ∧
      (∀ (a : ℕ) (x x₀ : HPlace k (FixedFieldInfDelta H)), ∃ (f : FixedFieldInfDelta H) (D E : HDiv k (FixedFieldInfDelta H)), f ≠ 0 ∧
        IsDivOf k (FixedFieldInfDelta H) f D ∧
          D = Finsupp.single x 1 - Finsupp.single x₀ 1 + ((l ^ a : ℕ) : ℤ) • E)

end G
end PadicSections

end
