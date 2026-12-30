import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def ConjugatePartnerAllLevels : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m t e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD → (∀ m' b, (LevelConstants p l D m' b).Finite) →
    ∀ s ta, IsInertiaSylowGenerator l D m s ta → ∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x ≠ 1 →
      ∃ x' ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x' ≠ 1 ∧
        ∀ m' b, m ≤ m' → ∃ e : ℕ, 1 ≤ e ∧ (ta ^ e, x' ^ e) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b

def PartnerMemInertia : Prop :=
    ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    ∀ s ta, IsInertiaSylowGenerator l D m s ta → ∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x ≠ 1 →
      ∃ W : ValuationSubring (RatFuncZModClosure p), InertAt x W

def PartnerIsProL : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) io ch m t e1 MD,
    HE.IsCorrespondenceDatum p l D io ch t m e1 MD → ∀ g ∈ (D.Km m).fixingSubgroup, IsProLElement l g →
      ∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) g, IsProLElement l x

def PartnerFixesConstants : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (D : HE.Datum K) io ch m t e1 MD,
    HE.IsCorrespondenceDatum p l D io ch t m e1 MD → ∀ g ∈ (D.Km m).fixingSubgroup,
      (∀ c ∈ kSet (K := K) p, g c = c) →
      ∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) g, x ∈ barPart (K := RatFunc (ZMod p)) p ⊤

theorem nontrivialPartnerGivesPlace_of_levels_inertia (hCF : ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
    ∀ (ka K : Type) [Field ka] [CharP ka p] [Field K] [Algebra ka K] (D : HE.Datum K),
      HE.DensityEvaluationRootConditions p l D → ∀ m' b, (LevelConstants p l D m' b).Finite)
    (hL : ConjugatePartnerAllLevels) (hI : PartnerMemInertia) : NontrivialPartnerGivesPlace := by
  intro p l _ hl hpl ka K _ _ _ _ _ hF D hR io ch hK m t ht htk e1 MD hC hN1 hN2 hNC hN4 hK3
    s ta hs x hx hx1
  obtain ⟨x', hx', hx'1, hlev⟩ :=
    hL p l hl hpl ka K D hR io ch hK m t e1 MD hC (hCF p l hl hpl ka K D hR) s ta hs x hx hx1
  obtain ⟨W, hW⟩ := hI p l hl hpl ka K hF D hR io ch hK m t ht htk e1 MD hC hN1 hN2 hNC hN4 hK3
    s ta hs x' hx' hx'1
  exact ⟨W, x', hx'1, hW, hx', hlev⟩

end G
end PadicSections

end
