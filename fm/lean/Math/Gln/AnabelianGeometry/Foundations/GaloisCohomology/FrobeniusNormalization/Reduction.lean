import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Reduction

noncomputable section

namespace PadicSections
namespace G

def TwistPowerRelation {K : Type} [Field K] (l : ℕ) (D : HE.Datum K) (si si₁ : HE.Cl K → HE.Cl K)
    (n n₁ : ℤ) : Prop :=
  ∀ b, 1 ≤ b → ∀ ze : HE.Cl K, ze ^ (HE.Qb l D b - 1) = 1 → si (ze ^ n) = si₁ (ze ^ n₁)

def ExistsTameInertiaElement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ x : HE.Cl K, x ∉ HE.kSet (K := K) p → ∀ F0 : Finset (HE.Cl K),
    ∃ E : Set (HE.Cl K), E.Finite ∧ ∀ c ∈ HE.kSet (K := K) p, c ∉ E →
    ∃ v : HE.Cl K → ℚ, 0 < v (x - c) ∧ (∀ f ∈ F0, f ≠ 0 → 0 ≤ v f) ∧
      (∀ a b : HE.Cl K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) ∧
      (∀ a b : HE.Cl K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (v a) (v b) ≤ v (a + b)) ∧
      (∀ a ∈ HE.kSet (K := K) p, a ≠ 0 → v a = 0) ∧
      ∀ F1 : Finset (HE.Cl K), ∀ U : Set (HE.GK K), IsOpen U → (1 : HE.GK K) ∈ U →
      ∃ g ∈ U, (∀ a ∈ HE.kSet (K := K) p, g a = a) ∧ ∃ (M : ℕ) (nf : HE.Cl K → ℤ), 0 < M ∧
        (∀ f ∈ F1, f ≠ 0 → (nf f : ℚ) = M * v f) ∧
        ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : HE.Cl K, IsPrimitiveRoot ze N ∧
          ∀ f ∈ F1, f ≠ 0 → ∀ w : HE.Cl K, w ^ N = f → g w = ze ^ nf f * w

def KummerZeroKillsPrimePart : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m b, 1 ≤ b → ∀ x ∈ D.Omm m, x ≠ 0 → HE.KummerClassVanishes p l D m x →
    ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
      ch m b x g ^ ((HE.Qb l D b - 1) / l ^ padicValNat l (HE.Qb l D b - 1)) = 1

def QuotientTwistRelations : Prop :=
  ExistsTameInertiaElement → KummerZeroKillsPrimePart →
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t) →
    ∀ m₀, ∀ t₀ ∈ D.Omm m₀, t₀ ∉ HE.algebraicConstants p D → ∀ y₀ si₀ si₀', y₀ ∉ HE.kSet (K := K) p →
      HE.IsInverseConstantAutPair p si₀ si₀' → IsTwistedKummerValue p l D io ch t₀ y₀ si₀ si₀' →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ y si si', y ∉ HE.kSet (K := K) p →
      HE.IsInverseConstantAutPair p si si' → IsTwistedKummerValue p l D io ch t y si si' →
    ∃ (siz siz' : HE.Cl K → HE.Cl K) (n₁ n₁' n₂ n₂' : ℤ), HE.IsInverseConstantAutPair p siz siz' ∧ n₁ ≠ 0 ∧ n₂ ≠ 0 ∧
      TwistPowerRelation l D si siz n₁ n₁' ∧ TwistPowerRelation l D si₀ siz n₂ n₂'

def FrobeniusPowerOfRelations : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D →
    ∀ (si si' si₀ si₀' siz siz' : HE.Cl K → HE.Cl K) (n₁ n₁' n₂ n₂' : ℤ),
      HE.IsInverseConstantAutPair p si si' → HE.IsInverseConstantAutPair p si₀ si₀' → HE.IsInverseConstantAutPair p siz siz' → n₁ ≠ 0 → n₂ ≠ 0 →
      TwistPowerRelation l D si siz n₁ n₁' → TwistPowerRelation l D si₀ siz n₂ n₂' → DifferByFrobeniusPowerOnRootsOfUnity p l si si₀

theorem twistsDifferByFrobenius_of_relations (h1 : ExistsTameInertiaElement) (h2 : KummerZeroKillsPrimePart) (h3 : QuotientTwistRelations) (h4 : FrobeniusPowerOfRelations) :
    TwistsDifferByFrobenius := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hCG m₀ t₀ ht₀ hk₀ y₀ si₀ si₀' hy₀ hau₀ hw₀
    m t ht hk y si si' hy hau hw
  obtain ⟨siz, siz', n₁, n₁', n₂, n₂', hauz, hn₁, hn₂, hr₁, hr₂⟩ :=
    h3 h1 h2 p l hp hl hpl ka K hK D hR io ch hKo hCG m₀ t₀ ht₀ hk₀ y₀ si₀ si₀' hy₀ hau₀ hw₀
      m t ht hk y si si' hy hau hw
  exact h4 p l hp hl hpl ka K hK D hR si si' si₀ si₀' siz siz' n₁ n₁' n₂ n₂' hau hau₀ hauz
    hn₁ hn₂ hr₁ hr₂

end G
end PadicSections
