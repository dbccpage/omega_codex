import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

noncomputable section

namespace PadicSections
namespace G

open HE

def InertiaTransferFiniteExt : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → p.Prime → l.Prime → p ≠ l →
    (∀ (F : IntermediateField K (Cl K)), FiniteDimensional K F →
      ∀ (r : ℕ) [Fact r.Prime], r ≠ p → TameGeneratorAndFrattiniForm p F (Cl K) r) → ProLInertiaInProcyclicClosure (K := K) p l

def FunctionFieldPlaceCondition : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → l.Prime → p ≠ l → ∀ D : Datum K, DensityEvaluationRootConditions p l D → ∀ io ch, EmbeddingWithCharacters p l D io ch →
      KummerClassZeroOfUnramified p l D

theorem placeCorrespondence_over_functionFields
    (hN1 : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r)
    (hN2 : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r)
    (hNc : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r)
    (hN4 : ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
      B.IsFunField ka K → p.Prime → l.Prime → p ≠ l → ProLInertiaInProcyclicClosure (K := K) p l)
    (hK3 : FunctionFieldPlaceCondition)
    (h0 : InertiaPartnerDichotomy) (h1 : AssociatedPlacesAgree) (h2 : FrobeniusPartnerConjStabilizer) (h3 : FrobeniusValueComparison) (h4 : InertiaKummerVanishing) (h5 : DegreeForcesProjectiveLinePlace) : BlockH := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 MD hC
  exact inertiaSylowAlternative_of_leaves h0 h1 h2 h3 h4 h5 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC
    (hN1 p) (hN2 p) (hNc p) (hN4 p l ka K hK Fact.out hl hpl) (hK3 p l ka K hK hl hpl D hR io ch hKo)

end G
end PadicSections

end
