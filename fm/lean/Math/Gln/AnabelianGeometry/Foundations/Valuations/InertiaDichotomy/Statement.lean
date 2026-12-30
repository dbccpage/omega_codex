import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def NontrivialPartnerGivesPlace : Prop :=
    ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    ∀ s ta, IsInertiaSylowGenerator l D m s ta → ∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x ≠ 1 →
      ∃ W, CServes p l D e1 t m ta W

def TrivialPartnersTrivialPart : Prop :=
    ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    ∀ s ta, IsInertiaSylowGenerator l D m s ta → (∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x = 1) →
        ∀ m' b e, m ≤ m' → 1 ≤ b → ta ^ e ∈ GLa l D m' b →
          ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ LevelConstants p l D m' b ∧ Q.coeff n ∈ LevelConstants p l D m' b) →
            P.eval t ≠ 0 → Q.eval t ≠ 0 → COneLPart l (ch m' b (P.eval t / Q.eval t) (ta ^ e)) 1

theorem inertiaPartnerDichotomy_of_halves (hA : NontrivialPartnerGivesPlace) (hI : TrivialPartnersTrivialPart) : InertiaPartnerDichotomy := by
  intro p l _ hl hpl ka K _ _ _ _ _ hF D hR io ch hK m t ht htk e1 MD hC hN1 hN2 hNC hN4 hK3 s ta hs
  by_cases h : ∃ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x ≠ 1
  · obtain ⟨x, hx, hx1⟩ := h
    exact Or.inr (hA p l hl hpl ka K hF D hR io ch hK m t ht htk e1 MD hC hN1 hN2 hNC hN4 hK3 s ta hs x hx hx1)
  · simp only [not_exists, not_and, not_not] at h
    exact Or.inl ⟨h, hI p l hl hpl ka K hF D hR io ch hK m t ht htk e1 MD hC hN1 hN2 hNC hN4 hK3 s ta hs h⟩

end G
end PadicSections

end
