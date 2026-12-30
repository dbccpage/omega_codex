import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.InertiaNormaliserStatements
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.FieldMaps

noncomputable section

namespace PadicSections
namespace G

open HE

def ProLInertiaInProcyclicClosure {K : Type} [Field K] (p l : ℕ) : Prop :=
  ∀ H : Subgroup (GK K), IsOpen (H : Set (GK K)) → ∀ s : ValuationSubring (Cl K), s ≠ ⊤ →
    ∀ y ∈ H, InertAt y s → IsProLElement l y →
    ∃ ta ∈ H, InertAt ta s ∧ IsProLElement l ta ∧ y ∈ closure (Subgroup.zpowers ta : Set (GK K)) ∧
      ∃ ph ∈ H, ∃ n, Fr p ph s n ∧ ph * ta * ph⁻¹ = ta ^ (p ^ n)

def KummerClassZeroOfUnramified {K : Type} [Field K] (p l : ℕ) (D : Datum K) : Prop :=
  ∀ m' (h : D.Om), h ∈ D.Omm m' → h ≠ 0 →
    (∀ (s : ValuationSubring (Cl K)) (y : GK K), y ∈ barPart (K := K) p (D.Km m').fixingSubgroup →
      InertAt y s → InKummerKernel p l D m' h y) → KummerClassVanishes p l D m' h

def InertiaPartnerDichotomy : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    (∀ s ta, IsInertiaSylowGenerator l D m s ta →
      ((∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x = 1) ∧
        ∀ m' b e, m ≤ m' → 1 ≤ b → ta ^ e ∈ GLa l D m' b →
          ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ LevelConstants p l D m' b ∧ Q.coeff n ∈ LevelConstants p l D m' b) →
            P.eval t ≠ 0 → Q.eval t ≠ 0 → COneLPart l (ch m' b (P.eval t / Q.eval t) (ta ^ e)) 1) ∨
      ∃ W, CServes p l D e1 t m ta W)

def AssociatedPlacesAgree : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    (∀ s ta W W', IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W → CServes p l D e1 t m ta W' →
      CSameK p D e1 W W')

def FrobeniusPartnerConjStabilizer : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    (∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
      ∃ ph ∈ (D.Km m).fixingSubgroup, ∃ n, Fr p ph s n ∧ ∀ z ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ph,
        ∃ c : RatFuncZModGaloisGroup p, CKeeps (c * z * c⁻¹) W)

def FrobeniusValueComparison : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    (∀ s ta W s' ta' W', IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
      IsInertiaSylowGenerator l D m s' ta' → CServes p l D e1 t m ta' W' →
      ∀ m', m ≤ m' → ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) →
        P.eval t ≠ 0 → Q.eval t ≠ 0 → P.eval t / Q.eval t ∈ D.Omm m' →
        KummerClassVanishes p l D m' (P.eval t / Q.eval t) →
        ∀ c c', CValAt p D e1 W P Q c → CValAt p D e1 W' P Q c' → COneLPart l c c')

def InertiaKummerVanishing : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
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

def DegreeForcesProjectiveLinePlace : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    (∀ m', m ≤ m' → ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) →
      P.eval t ≠ 0 → Q.eval t ≠ 0 → P.eval t / Q.eval t ∈ D.Omm m' →
      (∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W → ∃ c, CValAt p D e1 W P Q c) →
      KummerClassVanishes p l D m' (P.eval t / Q.eval t)) →
    (PlacesMeetInOnePlace p l D e1 t m → P0 p l D m t)

theorem inertiaSylowAlternative_of_leaves (h0 : InertiaPartnerDichotomy) (h1 : AssociatedPlacesAgree) (h2 : FrobeniusPartnerConjStabilizer) (h3 : FrobeniusValueComparison) (h4 : InertiaKummerVanishing) (h5 : DegreeForcesProjectiveLinePlace) :
    ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
      ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
        B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
        ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
        (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
        (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
        (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
        ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
      HE.InertiaSylowAlternative p l D ch t m e1 := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3
  have d0 := h0 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3
  have dz := h4 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3 d0
  exact ⟨d0, h1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3, h2 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3, h3 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3, dz, h5 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3 dz⟩

theorem blockH_of_leaves
    (hN1 : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r)
    (hN2 : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r)
    (hNc : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r)
    (hN4 : ∀ (p l : ℕ) (K : Type) [Field K], p.Prime → l.Prime → p ≠ l → ProLInertiaInProcyclicClosure (K := K) p l)
    (hK3 : ∀ (p l : ℕ) (K : Type) [Field K] (D : Datum K), DensityEvaluationRootConditions p l D → KummerClassZeroOfUnramified p l D)
    (h0 : InertiaPartnerDichotomy) (h1 : AssociatedPlacesAgree) (h2 : FrobeniusPartnerConjStabilizer) (h3 : FrobeniusValueComparison) (h4 : InertiaKummerVanishing) (h5 : DegreeForcesProjectiveLinePlace) : BlockH := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 MD hC
  exact inertiaSylowAlternative_of_leaves h0 h1 h2 h3 h4 h5 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 MD hC
    (hN1 p) (hN2 p) (hNc p) (hN4 p l K (Fact.out) hl hpl) (hK3 p l K D hR)

end G
end PadicSections

end
