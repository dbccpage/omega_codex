import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G

def PartnerPositivePowStable : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p)
    (t : D.Om) (m b : ℕ) (g : HE.GK K) (x : HE.RatFuncZModGaloisGroup p) (k : ℕ), 1 ≤ k →
    (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m b → (g ^ k, x ^ k) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m b

def DetectingPolynomialExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' →
    ∀ (M : Subgroup (HE.LevelConstantsFixingSubgroup p l D e1 m' b)), M.Normal → IsOpen (M : Set (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) →
    ∃ P₀ : Polynomial (Polynomial D.Om), P₀.Monic ∧ (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) ∧
      (bivariateTransport e1 P₀).Separable ∧ ∀ y (hy : y ∈ HE.LevelConstantsFixingSubgroup p l D e1 m' b),
        ((⟨y, hy⟩ : HE.LevelConstantsFixingSubgroup p l D e1 m' b) ∈ M ↔ ∀ α, (bivariateTransport e1 P₀).eval α = 0 → y α = α)

def InducedCharactersAsKummerSums : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → 1 ≤ b →
    ∀ x (hx : x ∈ HE.LevelConstantsFixingSubgroup p l D e1 m' b) (M : Subgroup (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) [M.Normal],
      IsOpen (M : Set (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) →
    ∀ ψ : Subgroup.zpowers (QuotientGroup.mk ⟨x, hx⟩ : HE.LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) →* ℂˣ,
      (∀ z, ψ z ^ (HE.Qb l D b - 1) = 1) →
    ∃ P₀ Bp : Polynomial (Polynomial D.Om), P₀.Monic ∧
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b ∧ (Bp.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) ∧
      (bivariateTransport e1 P₀).Separable ∧ (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0) ∧
    ∃ (om : (HE.rootsField D.Om l b)ˣ →* ℂˣ) (c : ℂ),
      ∀ y (hy : y ∈ HE.LevelConstantsFixingSubgroup p l D e1 m' b), (∃ a : ℕ, (⟨y, hy⟩ : HE.LevelConstantsFixingSubgroup p l D e1 m' b) ^ (l ^ a) ∈ M) →
      ∀ e, HE.IsFactorialSplittingExponent p P₀.natDegree (HE.Qb l D b) e →
      ∀ w : HE.RatFuncZModClosure p → HE.RatFuncZModClosure p, (∀ α, (bivariateTransport e1 P₀).eval α = 0 →
          w α ^ (HE.Qb l D b - 1) = (bivariateTransport e1 Bp).eval α) →
      ∀ zf : HE.RatFuncZModClosure p → (HE.rootsField D.Om l b)ˣ,
        (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (y ^ e) α = α →
          e1 ((zf α : HE.rootsField D.Om l b) : D.Om) = (y ^ e) (w α) / w α) →
        inducedCharacterFromCyclic (QuotientGroup.mk ⟨x, hx⟩ : HE.LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) ψ (QuotientGroup.mk ⟨y, hy⟩) =
          c * ∑ᶠ α ∈ {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (y ^ e) α = α}, ((om (zf α) : ℂˣ) : ℂ)

def KummerExponentExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ b, 1 ≤ b → ∀ d, ∃ e, HE.IsFactorialSplittingExponent p d (HE.Qb l D b) e

def KummerRootsExist : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → 1 ≤ b → ∀ P₀ Bp : Polynomial (Polynomial D.Om),
    ∃ w : HE.RatFuncZModClosure p → HE.RatFuncZModClosure p, ∀ α, (bivariateTransport e1 P₀).eval α = 0 →
      w α ^ (HE.Qb l D b - 1) = (bivariateTransport e1 Bp).eval α

def KummerValuesInConstantUnits : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → 1 ≤ b → ∀ P₀ Bp : Polynomial (Polynomial D.Om),
    (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b ∧ (Bp.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) →
    (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0) →
    ∀ y ∈ HE.LevelConstantsFixingSubgroup p l D e1 m' b, ∀ e : ℕ, ∀ w : HE.RatFuncZModClosure p → HE.RatFuncZModClosure p, (∀ α, (bivariateTransport e1 P₀).eval α = 0 →
        w α ^ (HE.Qb l D b - 1) = (bivariateTransport e1 Bp).eval α) →
    ∃ zf : HE.RatFuncZModClosure p → (HE.rootsField D.Om l b)ˣ, ∀ α, (bivariateTransport e1 P₀).eval α = 0 → (y ^ e) α = α →
      e1 ((zf α : HE.rootsField D.Om l b) : D.Om) = (y ^ e) (w α) / w α

end G
end PadicSections

end
