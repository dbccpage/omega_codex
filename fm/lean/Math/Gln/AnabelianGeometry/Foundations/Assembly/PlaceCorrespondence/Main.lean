import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.FunctionFields


noncomputable section

namespace PadicSections
namespace G

open HE

def InertiaKummerVanishingSylow : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    (∀ s : ValuationSubring (Cl K), s ≠ ⊤ → ∃ ta, IsInertiaSylowGenerator l D m s ta) →
    (∀ s ta, IsInertiaSylowGenerator l D m s ta →
      ((∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x = 1) ∧
        ∀ m' b e, m ≤ m' → 1 ≤ b → ta ^ e ∈ GLa l D m' b →
          ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ LevelConstants p l D m' b ∧ Q.coeff n ∈ LevelConstants p l D m' b) →
            P.eval t ≠ 0 → Q.eval t ≠ 0 → COneLPart l (ch m' b (P.eval t / Q.eval t) (ta ^ e)) 1) ∨
      ∃ W, CServes p l D e1 t m ta W) →
    (∀ m', m ≤ m' → ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) →
      P.eval t ≠ 0 → Q.eval t ≠ 0 → P.eval t / Q.eval t ∈ D.Omm m' →
      (∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W → ∃ c, CValAt p D e1 W P Q c) →
      KummerClassVanishes p l D m' (P.eval t / Q.eval t))

def InertiaSylowGeneratorTransfer : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → p.Prime → l.Prime → p ≠ l →
    ∀ D : Datum K, DensityEvaluationRootConditions p l D → (∀ (F : IntermediateField K (Cl K)), FiniteDimensional K F →
      ∀ (r : ℕ) [Fact r.Prime], r ≠ p → TameGeneratorAndFrattiniForm p F (Cl K) r) →
      ∀ m, ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → ∃ ta, IsInertiaSylowGenerator l D m s ta

theorem blockH_of_leaves_n4
    (hN1 : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r)
    (hN2 : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r)
    (hNc : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r)
    (hN4 : ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → p.Prime → l.Prime → p ≠ l →
      (∀ (F : IntermediateField K (Cl K)), FiniteDimensional K F →
      ∀ (r : ℕ) [Fact r.Prime], r ≠ p → TameGeneratorAndFrattiniForm p F (Cl K) r))
    (hB4 : InertiaTransferFiniteExt) (hBS : InertiaSylowGeneratorTransfer) (hK3 : FunctionFieldPlaceCondition)
    (h0 : InertiaPartnerDichotomy) (h1 : AssociatedPlacesAgree) (h2 : FrobeniusPartnerConjStabilizer) (h3 : FrobeniusValueComparison) (h4 : InertiaKummerVanishingSylow) (h5 : DegreeForcesProjectiveLinePlace) : BlockH := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 MD hC
  have n4 := hN4 p l ka K hK Fact.out hl hpl
  have c4 := hB4 p l ka K hK Fact.out hl hpl n4
  have k3 := hK3 p l ka K hK hl hpl D hR io ch hKo
  have sy := hBS p l ka K hK Fact.out hl hpl D hR n4 m
  have d0 := h0 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC (hN1 p) (hN2 p) (hNc p) c4 k3
  have dz := h4 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC (hN1 p) (hN2 p) (hNc p) c4 k3
    sy d0
  exact ⟨d0, h1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC (hN1 p) (hN2 p) (hNc p) c4 k3,
    h2 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC (hN1 p) (hN2 p) (hNc p) c4 k3,
    h3 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC (hN1 p) (hN2 p) (hNc p) c4 k3, dz,
    h5 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC (hN1 p) (hN2 p) (hNc p) c4 k3 dz⟩

end G
end PadicSections

end
