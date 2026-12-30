import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.ProRElements

noncomputable section

namespace PadicSections
namespace G

def PartnersMemSmallIndex : Prop := RootC1 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ r : ℕ, r.Prime → ∀ (N : Subgroup (HE.RatFuncZModGaloisGroup p)) [N.Normal], IsOpen (N : Set (HE.RatFuncZModGaloisGroup p)) →
    Nat.card (HE.RatFuncZModGaloisGroup p ⧸ N) < r → ∀ (y : (D.Km m).fixingSubgroup) (x : HE.RatFuncZModGaloisGroup p), IsProRElement r y →
      (y, x) ∈ levelZeroPartners D e1 t m → x ∈ N

def InducedCharacterAtPartners : Prop := RootC1 → RootC2 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (HE.RatFuncZModGaloisGroup p), MD.CC = levelZeroPartners D e1 t m →
  ∀ r ∈ {r | r.Prime ∧ r ≠ l ∧ ∃ b, 1 ≤ b ∧ r ∣ HE.Qb l D b - 1},
  ∀ (N : Subgroup (HE.RatFuncZModGaloisGroup p)) [N.Normal], IsOpen (N : Set (HE.RatFuncZModGaloisGroup p)) →
    Nat.card (HE.RatFuncZModGaloisGroup p ⧸ N) < r →
    ∀ be : HE.RatFuncZModGaloisGroup p → ZMod r, IsOpenKernelCharOn r N be → ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
    ∃ (M H' : Subgroup (D.Km m).fixingSubgroup), IsOpenNormalSubgroup M ∧ M ≤ H' ∧ IsOpenNormalSubgroup H' ∧ ¬ r ∣ H'.index ∧
      ∃ (d₁ d₂ : ℕ) (ρ₁ : H' →* GL (Fin d₁) ℂ) (ρ₂ : H' →* GL (Fin d₂) ℂ),
        (∀ y : H', (y : (D.Km m).fixingSubgroup) ∈ M → ρ₁ y = 1 ∧ ρ₂ y = 1) ∧
        ∀ (y : H') (x : HE.RatFuncZModGaloisGroup p), IsProRElement r (y : (D.Km m).fixingSubgroup) →
          ((y : (D.Km m).fixingSubgroup), x) ∈ MD.CC → x ∈ N →
          (ρ₁ y : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (ρ₂ y : Matrix (Fin d₂) (Fin d₂) ℂ).trace =
            ∑ᶠ ga : HE.RatFuncZModGaloisGroup p ⧸ N, ζ ^ (be (ga.out * x * ga.out⁻¹)).val

end G
end PadicSections

end
