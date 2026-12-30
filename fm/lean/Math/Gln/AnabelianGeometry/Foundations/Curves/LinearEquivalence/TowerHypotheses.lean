import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerDivisors

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

section
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def TwistedKummerRelation (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (H : Subgroup (Gal ka₂ K₂ l)) (u₀ : ℕ) : FixedFieldInfDelta H → FixedFieldInfDelta (partner al H) → Prop :=
  fun f f' => PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 (f : M ka₂ K₂ l)
    ((f' ^ u₀ : FixedFieldInfDelta (partner al H)) : M ka₁ K₁ l)
end

def TwistedKummerRelationProperties : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂]
    [Finite ka₂] [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∃ u₀ : ℕ, ¬ (l : ℤ) ∣ u₀ ∧
          (∀ f f', TwistedKummerRelation al z z' H u₀ f f' → f ≠ 0 ∧ f' ≠ 0) ∧
          (∀ f : FixedFieldInfDelta H, f ≠ 0 → ∃ f', TwistedKummerRelation al z z' H u₀ f f') ∧
          (∀ f' : FixedFieldInfDelta (partner al H), f' ≠ 0 → ∃ f, TwistedKummerRelation al z z' H u₀ f f') ∧
          (∀ f f' g g', TwistedKummerRelation al z z' H u₀ f f' → TwistedKummerRelation al z z' H u₀ g g' →
            TwistedKummerRelation al z z' H u₀ (f * g) (f' * g')) ∧
          (∀ f f' (D : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H))
            (D' : HDiv (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H))),
            TwistedKummerRelation al z z' H u₀ f f' → IsDivOf _ _ f D → IsDivOf _ _ f' D' →
              ∃ N, D' = Finsupp.domCongr β D + (l : ℤ) • N)

def ExactDifferentialEvenDivisor : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka 2] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∃ (t : FixedFieldInfDelta H) (BB : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
        FormDivIs (dd (k := towerFieldConstants (FixedFieldInfDelta H)) t) (2 • BB) ∧ IsHalfCanonicalDivisor BB

def OrdinarityFormsAgree : Prop :=
  ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (BB D : HDiv k F),
    IsNewPartOrdinary l BB D ↔ Ord l BB D

def OrdinarityUnitMultiple : Prop :=
  ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], l.Prime → ∀ u₀ : ℕ,
    ¬ (l : ℤ) ∣ u₀ → ∀ BB D : HDiv k F, (∃ f : F, f ≠ 0 ∧ IsDivOf k F f D) →
      (Ord l BB ((u₀ : ℤ) • D) ↔ Ord l BB D)

def DivisorOfPower : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (f : F) (D : HDiv k F) (n : ℕ),
    IsDivOf k F f D → IsDivOf k F (f ^ n) ((n : ℤ) • D)

theorem linearEquivalenceInputsOverConstants_of (hS : TwistedKummerRelationProperties) (hBBs : ExactDifferentialEvenDivisor) (hOE : OrdinarityFormsAgree) (hOU : OrdinarityUnitMultiple)
    (hpow : DivisorOfPower) (hop : PartnerSubgroupIsOpen) : LinearEquivalenceInputsOverConstants := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hH hK hA hB H hHo β hβ
  have hH0 := hH
  obtain ⟨hl, -, -, -, hF₁, hF₂, -⟩ := hH0
  obtain ⟨u₀, hu₀, hnz, htot, htot', hmul, hdivS⟩ := hS l ka₁ ka₂ K₁ K₂ al z z' be hH hK hA H hHo β hβ
  obtain ⟨t, BB, ht, hBB⟩ := hBBs l ka₂ K₂ hl hF₂ H hHo
  obtain ⟨t', BB', ht', hBB'⟩ := hBBs l ka₁ K₁ hl hF₁ (partner al H) (hop l ka₁ ka₂ K₁ K₂ al H hHo)
  refine ⟨TwistedKummerRelation al z z' H u₀, BB, BB', hBB, hBB', ⟨hnz, htot, htot', hmul, hdivS, ?_⟩⟩
  intro f f' D D' hSf hD hD' hnp
  have hD'' := hpow _ _ f' D' u₀ hD'
  have e := hB H hHo f (f' ^ u₀) hSf t BB D t' BB' ((u₀ : ℤ) • D') ht hD ht' hD'' hnp
  rw [hOE, hOE, e]
  exact hOU l _ _ hl u₀ hu₀ BB' D' ⟨f', (hnz f f' hSf).2, hD'⟩

end G
end PadicSections

end
