import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G

def levelZeroPartners {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p)
    (t : D.Om) (m : ℕ) : Set ((D.Km m).fixingSubgroup × HE.RatFuncZModGaloisGroup p) :=
  {q | ((q.1 : HE.GK K), q.2) ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m}

def AbsoluteGaloisCompact : Prop := ∀ (E : Type) [Field E], CompactSpace (HE.GK E)

def OpenNormalSeparate : Prop := ∀ (E : Type) [Field E] (x : HE.GK E),
  (∀ N : Subgroup (HE.GK E), IsOpenNormalSubgroup N → x ∈ N) → x = 1

def ConstantDegreeExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p],
  ∃ dg : HE.GK E → ProfiniteInteger, (∀ g, HE.CDegIs p g (dg g)) ∧ IsProfiniteDegree dg

def ConstantDegreeUnique : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p]
  (g : HE.GK E) (a b : ProfiniteInteger), HE.CDegIs p g a → HE.CDegIs p g b → a = b

def ConstantDegreeSurjective : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ProfiniteInteger), ∃ x : HE.RatFuncZModGaloisGroup p, HE.CDegIs p x a

def DegreesMultiplesDense : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∃ d0 : ℕ, 0 < d0 ∧ (∃ g : (D.Km m).fixingSubgroup, HE.CDegIs p (g : HE.GK K) (ProfiniteInteger.ofNat d0)) ∧
    (∀ a : ProfiniteInteger, ∃ g : (D.Km m).fixingSubgroup, HE.CDegIs p (g : HE.GK K) (ProfiniteInteger.mul (ProfiniteInteger.ofNat d0) a)) ∧
    (∀ g : (D.Km m).fixingSubgroup, ∃ a : ProfiniteInteger, HE.CDegIs p (g : HE.GK K) (ProfiniteInteger.mul (ProfiniteInteger.ofNat d0) a)) ∧
    Dense {g : (D.Km m).fixingSubgroup | ∃ k : ℕ, 0 < k ∧ HE.CDegIs p (g : HE.GK K) (ProfiniteInteger.ofNat k)}

def LevelZeroPartnerExists : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ g : (D.Km m).fixingSubgroup, ∃ x, (g, x) ∈ levelZeroPartners D e1 t m

def LevelZeroConjLeftStable : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ g x (c : (D.Km m).fixingSubgroup), (g, x) ∈ levelZeroPartners D e1 t m → (c * g * c⁻¹, x) ∈ levelZeroPartners D e1 t m

def LevelZeroConjRightStable : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ g x (c : HE.RatFuncZModGaloisGroup p), (g, x) ∈ levelZeroPartners D e1 t m → (g, c * x * c⁻¹) ∈ levelZeroPartners D e1 t m

def LevelZeroProfinitePowStable : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ g x g₁ x₁ (a : ProfiniteInteger), (g, x) ∈ levelZeroPartners D e1 t m → IsProfinitePow g a g₁ → IsProfinitePow x a x₁ →
    (g₁, x₁) ∈ levelZeroPartners D e1 t m

def PartnersSameDegree : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ g x, (g, x) ∈ levelZeroPartners D e1 t m → ∀ a, HE.CDegIs p (g : HE.GK K) a → HE.CDegIs p x a

def LevelZeroCyclicClassLocallyConstant : Prop := RootC1 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ (N : Subgroup (HE.RatFuncZModGaloisGroup p)) [N.Normal], IsOpen (N : Set (HE.RatFuncZModGaloisGroup p)) →
    ∃ N'' : Subgroup (D.Km m).fixingSubgroup, IsOpenNormalSubgroup N'' ∧ ∀ g g' x x', g⁻¹ * g' ∈ N'' →
      (g, x) ∈ levelZeroPartners D e1 t m → (g', x') ∈ levelZeroPartners D e1 t m → SameCyclicClassMod N x x'

def LevelZeroClauseViaMackey : Prop := RootC1 → RootC2 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1, HE.IsConstantFieldEmbedding p D e1 →
  ∀ MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (HE.RatFuncZModGaloisGroup p), MD.CC = levelZeroPartners D e1 t m →
    HasVirtualCharForPrimes MD {r | r.Prime ∧ r ≠ l ∧ ∃ b, 1 ≤ b ∧ r ∣ HE.Qb l D b - 1}

end G
end PadicSections

end
