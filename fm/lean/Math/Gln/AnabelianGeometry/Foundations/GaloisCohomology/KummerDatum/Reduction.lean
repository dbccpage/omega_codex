import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main

noncomputable section

namespace PadicSections
namespace G

def IsTwistedKummerValue {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (io : D.Om → HE.Cl K)
    (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (t : D.Om) (y : HE.Cl K) (si si' : HE.Cl K → HE.Cl K) :
    Prop :=
  ∀ (P Q : Polynomial D.Om), (∀ n, P.coeff n ∈ HE.algebraicConstants p D ∧ Q.coeff n ∈ HE.algebraicConstants p D) →
    P ≠ 0 → Q ≠ 0 →
    ∃ (m' C : ℕ) (U : Set (HE.GK K)), P.eval t / Q.eval t ∈ D.Omm m' ∧ 1 ≤ C ∧ Nat.Coprime C l ∧
      IsOpen U ∧ (1 : HE.GK K) ∈ U ∧
      ∀ b, 1 ≤ b → ∀ g ∈ U, g ∈ HE.barPart (K := K) p ⊤ → g ∈ HE.GLa l D m' b →
        ∀ w : HE.Cl K, w ^ (HE.Qb l D b - 1) =
            (HE.mapCoefficients₂ D (si' ∘ io) P).eval y / (HE.mapCoefficients₂ D (si' ∘ io) Q).eval y →
          ch m' b (P.eval t / Q.eval t) g ^ C = si (g w / w) ^ C

theorem isTwistedKummerValue_iff {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (io : D.Om → HE.Cl K)
    (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (t : D.Om) :
    HE.GOut p l D io ch t ↔ ∃ (y : HE.Cl K) (si si' : HE.Cl K → HE.Cl K),
      y ∉ HE.kSet (K := K) p ∧ HE.IsInverseConstantAutPair p si si' ∧ IsTwistedKummerValue p l D io ch t y si si' := Iff.rfl

def DifferByFrobeniusPowerOnRootsOfUnity {K : Type} [Field K] (p l : ℕ) (si si₀ : HE.Cl K → HE.Cl K) : Prop :=
  ∃ k : ℕ, (∀ x : HE.Cl K, (∃ j : ℕ, x ^ (l ^ j) = 1) → si x = si₀ (x ^ (p ^ k))) ∨
    (∀ x : HE.Cl K, (∃ j : ℕ, x ^ (l ^ j) = 1) → si₀ x = si (x ^ (p ^ k)))

def TwistsDifferByFrobenius : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t) →
    ∀ m₀, ∀ t₀ ∈ D.Omm m₀, t₀ ∉ HE.algebraicConstants p D → ∀ y₀ si₀ si₀', y₀ ∉ HE.kSet (K := K) p →
      HE.IsInverseConstantAutPair p si₀ si₀' → IsTwistedKummerValue p l D io ch t₀ y₀ si₀ si₀' →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ y si si', y ∉ HE.kSet (K := K) p →
      HE.IsInverseConstantAutPair p si si' → IsTwistedKummerValue p l D io ch t y si si' → DifferByFrobeniusPowerOnRootsOfUnity p l si si₀

def KummerDatumWithTwists : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t) →
    ∃ (d : KummerDatumOverConstants p l D io) (T : (HE.Cl K → HE.Cl K) →
        (Multiplicative d.DD →* Multiplicative d.DD)),
      (∀ f, Function.Injective (T f)) ∧ (∀ f s x, T f (d.sDD s x) = d.sDD s (T f x)) ∧
      ∀ si₀ si₀' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair p si₀ si₀' →
      ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ y si si', y ∉ HE.kSet (K := K) p →
        HE.IsInverseConstantAutPair p si si' → IsTwistedKummerValue p l D io ch t y si si' → DifferByFrobeniusPowerOnRootsOfUnity p l si si₀ →
        ∃ y₁ σ, (d.toFree ((T si₀).comp d.ka)).HasTwistedCharacterValue t y₁ σ

theorem existsKummerDatumNormalisation_of_twists (hA : TwistsDifferByFrobenius) (hB : KummerDatumWithTwists) : ExistsKummerDatumNormalisation := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hCG m₀ t₀ ht₀ hk₀ hg₀
  obtain ⟨y₀, si₀, si₀', hy₀, hau₀, hw₀⟩ := hg₀
  obtain ⟨d, T, hTi, hTs, hT⟩ := hB p l hp hl hpl ka K hK D hR io ch hKo hCG
  refine ⟨d, T si₀, hTi si₀, hTs si₀, ?_⟩
  intro m t ht hk hg
  obtain ⟨y, si, si', hy, hau, hw⟩ := hg
  have hfr := hA p l hp hl hpl ka K hK D hR io ch hKo hCG m₀ t₀ ht₀ hk₀ y₀ si₀ si₀' hy₀ hau₀ hw₀
    m t ht hk y si si' hy hau hw
  obtain ⟨y₁, σ, hG⟩ := hT si₀ si₀' hau₀ m t ht hk y si si' hy hau hw hfr
  refine ⟨fun h0 => hk ((d.k0_eq t).1 h0), y₁, σ, hG⟩

end G
end PadicSections
