import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.ClassFunction

noncomputable section

namespace PadicSections
namespace G

def LevelOfIndexPrimeTo : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ r ∈ {r | r.Prime ∧ r ≠ l ∧ ∃ b, 1 ≤ b ∧ r ∣ HE.Qb l D b - 1},
  ∃ m' b, m ≤ m' ∧ 1 ≤ b ∧ r ∣ HE.Qb l D b - 1 ∧ HE.GLa l D m' b ≤ (D.Km m).fixingSubgroup ∧
    IsOpenNormalSubgroup ((HE.GLa l D m' b).comap (D.Km m).fixingSubgroup.subtype) ∧
    ¬ r ∣ ((HE.GLa l D m' b).comap (D.Km m).fixingSubgroup.subtype).index

def KummerInducedCharacterAtLevel : Prop := RootC1 → RootC2 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ m' b, m ≤ m' → 1 ≤ b → ∀ r : ℕ, r.Prime → r ≠ l → r ∣ HE.Qb l D b - 1 →
  ∀ (N : Subgroup (HE.RatFuncZModGaloisGroup p)) [N.Normal], IsOpen (N : Set (HE.RatFuncZModGaloisGroup p)) →
    Nat.card (HE.RatFuncZModGaloisGroup p ⧸ N) < r →
    ∀ be : HE.RatFuncZModGaloisGroup p → ZMod r, IsOpenKernelCharOn r N be → ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
    ∃ N₀, HE.OpenNormalIn (HE.GLa l D m' b) N₀ ∧ ∃ Th : HE.GK K → ℂ,
      HE.DiffChar (HE.GLa l D m' b) N₀ Th ∧
      ∀ g x, (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b → x ∈ N →
        Th g = ∑ᶠ ga : HE.RatFuncZModGaloisGroup p ⧸ N, ζ ^ (be (ga.out * x * ga.out⁻¹)).val

end G
end PadicSections

end
