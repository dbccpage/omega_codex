import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def KummerVanishingTrivialPart : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m b, 1 ≤ b → ∀ h ∈ D.Omm m, h ≠ 0 → KummerClassVanishes p l D m h →
    ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, g ∈ GLa l D m b →
      COneLPart l (ch m b h g) 1

def PartnerRaisesConstants : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    ∀ m' b, m ≤ m' → ∀ ph y, (ph, y) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b →
      ∀ (s : ValuationSubring (Cl K)) n, Fr p ph s n →
        ∀ c ∈ kSet (K := RatFunc (ZMod p)) p, y c = c ^ (p ^ n)

def FrobeniusPartnerAtLevel : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    ∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
    ∀ m' b, m ≤ m' → 1 ≤ b → ∀ ph ∈ GLa l D m' b, ∀ n, Fr p ph s n →
      ∀ ta1 ∈ GLa l D m' b, InertAt ta1 s → IsProLElement l ta1 → ph * ta1 * ph⁻¹ = ta1 ^ (p ^ n) →
      ∀ e, 1 ≤ e → ta ^ e ∈ closure (Subgroup.zpowers ta1 : Set (GK K)) →
      ∀ x : RatFuncZModGaloisGroup p, x ≠ 1 → InertAt x W → (ta ^ e, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b →
        ∃ y, (ph, y) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b ∧ CKeeps y W

def FrobeniiEqualDegree : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    ∀ s ta W s' ta' W', IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
      IsInertiaSylowGenerator l D m s' ta' → CServes p l D e1 t m ta' W' → ∀ m', m ≤ m' →
      ∃ b f N, 1 ≤ b ∧ 1 ≤ f ∧ Qb l D b = p ^ f ∧ l ∣ p ^ f - 1 ∧ f ∣ N ∧ Nat.Coprime (N / f) l ∧
        ∃ ph ∈ GLa l D m' b, ∃ ph' ∈ GLa l D m' b, Fr p ph s N ∧ Fr p ph' s' N ∧
          (∃ y, (ph, y) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b ∧ CKeeps y W) ∧
          (∃ y', (ph', y') ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b ∧ CKeeps y' W')

end G
end PadicSections

end
