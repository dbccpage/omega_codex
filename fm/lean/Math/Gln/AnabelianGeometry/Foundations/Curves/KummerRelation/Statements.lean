import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.OddCharacteristicHypothesis
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part04
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.OrdinarityOverConstants

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

structure IsKummerRelation (n : ℕ) (β : HPlace k F ≃ HPlace k' F') (S : F → F' → Prop) : Prop where
  ne : ∀ f f', S f f' → f ≠ 0 ∧ f' ≠ 0
  tot : ∀ f : F, f ≠ 0 → ∃ f', S f f'
  tot' : ∀ f' : F', f' ≠ 0 → ∃ f, S f f'
  mul : ∀ f f' g g', S f f' → S g g' → S (f * g) (f' * g')
  inv : ∀ f f', S f f' → S f⁻¹ f'⁻¹
  powL : ∀ f f' (c : F), c ≠ 0 → S f f' → S (f * c ^ n) f'
  powR : ∀ f f' (c' : F'), c' ≠ 0 → S f f' → S f (f' * c' ^ n)
  pow : ∀ f f', S f f' → ((∃ c : F, c ^ n = f) ↔ (∃ c' : F', c' ^ n = f'))
  div : ∀ f f' (D : HDiv k F) (D' : HDiv k' F'), S f f' → IsDivOf k F f D → IsDivOf k' F' f' D' →
    ∃ N : HDiv k' F', D' = divisorEquivOfPlaceEquiv β D + (n : ℤ) • N

end

section
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def PowerKummerRelation (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (H : Subgroup (Gal ka₂ K₂ l)) (a u : ℕ) : FixedFieldInfDelta H → FixedFieldInfDelta (partner al H) → Prop :=
  fun f f' => PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) a (f : M ka₂ K₂ l)
    ((f' ^ u : FixedFieldInfDelta (partner al H)) : M ka₁ K₁ l)
end

def LayersAreFunctionFields : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → l.Prime → (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      IsAlgClosed (towerFieldConstants (FixedFieldInfDelta H)) ∧ IsFunField (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)

def ExistsKummerRelation : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∀ a : ℕ, ∃ u : ℕ, ¬ (l : ℤ) ∣ u ∧ IsKummerRelation (l ^ a) β (PowerKummerRelation al z z' H a u)

def GoodTriplesMatch : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∀ a u : ℕ, p < l ^ a → ¬ (l : ℤ) ∣ u → IsKummerRelation (l ^ a) β (PowerKummerRelation al z z' H a u) →
        ∀ (A B D : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H))
          (D' : HDiv (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)))
          (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), IsReducedPair A B →
          IsDivOf _ _ f (A - B + ((l ^ a : ℕ) : ℤ) • D) → PowerKummerRelation al z z' H a u f f' →
          IsDivOf _ _ f' (divisorEquivOfPlaceEquiv β A - divisorEquivOfPlaceEquiv β B + ((l ^ a : ℕ) : ℤ) • D') →
            (NoExactFormTriple p l (l ^ a) A B D ↔ NoExactFormTriple p l (l ^ a) (divisorEquivOfPlaceEquiv β A) (divisorEquivOfPlaceEquiv β B) D')

def TInBothWaysOfRelation : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field k']
    [IsAlgClosed k'] [Field F'] [Algebra k' F'], IsFunField k F → IsFunField k' F' → 0 < n →
    ∀ (β : HPlace k F ≃ HPlace k' F') (S : F → F' → Prop), IsKummerRelation n β S →
    (∀ X : HDiv k F, (divisorEquivOfPlaceEquiv β X).deg = X.deg) →
    (∀ (A B D : HDiv k F) (D' : HDiv k' F') (f : F) (f' : F'), IsReducedPair A B →
      IsDivOf k F f (A - B + (n : ℤ) • D) → S f f' →
      IsDivOf k' F' f' (divisorEquivOfPlaceEquiv β A - divisorEquivOfPlaceEquiv β B + (n : ℤ) • D') →
        (NoExactFormTriple p l n A B D ↔ NoExactFormTriple p l n (divisorEquivOfPlaceEquiv β A) (divisorEquivOfPlaceEquiv β B) D')) →
    ∃ (mp : WGa k F n →+ Pic k' F') (mp' : WGa k' F' n →+ Pic k F),
      TIn p l n β mp ∧ TIn p l n β.symm mp'

def TInBothWaysOddChar : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∀ a : ℕ, p < l ^ a →
          ∃ (mp : WGa (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) (l ^ a) →+
                Pic (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)))
            (mp' : WGa (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)) (l ^ a) →+
                Pic (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
            TIn p l (l ^ a) β mp ∧ TIn p l (l ^ a) β.symm mp'

end G
end PadicSections

end
