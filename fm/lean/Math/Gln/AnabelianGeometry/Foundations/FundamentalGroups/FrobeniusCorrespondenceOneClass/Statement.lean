import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def LevelPartnersInLevelGroup : Prop := ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K)
  (e1 : D.Om → HE.RatFuncZModClosure p) (t : D.Om) (m b : ℕ) (g : HE.GK K) (x : HE.RatFuncZModGaloisGroup p),
  (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m b → x ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b

def C3DegEq : Prop := ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (D : HE.Datum K)
  (e1 : D.Om → HE.RatFuncZModClosure p) (t : D.Om) (m b : ℕ) (g : HE.GK K) (x : HE.RatFuncZModGaloisGroup p),
  (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m b → ∀ a, HE.CDegIs p g a → HE.CDegIs p x a

def C3DegHom : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p],
  ∃ dg : ∀ n : ℕ, HE.GK E →* Multiplicative (ZMod n), (∀ n, IsOpen ((dg n).ker : Set (HE.GK E))) ∧
    ∀ (g : HE.GK E) (a : ProfiniteInteger), HE.CDegIs p g a → ∀ n : ℕ+, Multiplicative.toAdd (dg n g) = a.1 n

def C3Bridge : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' →
    ∀ (M : Subgroup (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) [M.Normal], IsOpen (M : Set (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) →
    ∀ H : Subgroup (HE.LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M),
    ∃ P₀ : Polynomial (Polynomial D.Om), P₀.Monic ∧
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) ∧ (bivariateTransport e1 P₀).Separable ∧
      ∀ x : HE.LevelConstantsFixingSubgroup p l D e1 m' b,
        {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x : HE.RatFuncZModGaloisGroup p) α = α}.ncard =
          Nat.card (MulAction.fixedBy ((HE.LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) ⧸ H)
            (QuotientGroup.mk x : HE.LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M))

def CyclicClassLocallyConstant : Prop := RootC1 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' →
    ∀ (M : Subgroup (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) [M.Normal], IsOpen (M : Set (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) →
    ∃ N, HE.OpenNormalIn (HE.GLa l D m' b) N ∧
      ∀ (g g' : HE.GK K) (x x' : HE.LevelConstantsFixingSubgroup p l D e1 m' b), g ∈ HE.GLa l D m' b → g⁻¹ * g' ∈ N →
        (g, (x : HE.RatFuncZModGaloisGroup p)) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b → (g', (x' : HE.RatFuncZModGaloisGroup p)) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b →
        ∃ c : HE.LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M,
          Subgroup.zpowers (c * QuotientGroup.mk x * c⁻¹) = Subgroup.zpowers (QuotientGroup.mk x')

def C3Roots : Prop := ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] (D : HE.Datum K), HE.OmAx l D →
  ∀ k : ℕ, ∃ b0, ∀ b, b0 ≤ b → l ^ k ∣ HE.Qb l D b - 1

def C3Mono : Prop := ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K)
  (e1 : D.Om → HE.RatFuncZModClosure p) (m b b' : ℕ), b ≤ b' → HE.LevelConstantsFixingSubgroup p l D e1 m b' ≤ HE.LevelConstantsFixingSubgroup p l D e1 m b

def GeometricPartInEveryLevelGroup : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (K : Type) [Field K] [CharP K p]
  (D : HE.Datum K) (m b b' : ℕ) (g : HE.GK K),
  g ∈ HE.barPart (K := K) p (HE.GLa l D m b) → g ∈ HE.barPart (K := K) p (HE.GLa l D m b')

def ConjugateOfPositiveDegree : Prop :=
  ConjugateOfFiniteQuotients →
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P]
    (dg : ∀ n : ℕ, P →* Multiplicative (ZMod n)), (∀ n, IsOpen ((dg n).ker : Set P)) →
    ∀ (x x' : P) (d : ℕ), 0 < d → (∀ n, 0 < n → Multiplicative.toAdd (dg n x) = d) →
    (∀ n, 0 < n → Multiplicative.toAdd (dg n x') = d) →
    (∀ (N : Subgroup P) [N.Normal], IsOpen (N : Set P) →
      ∃ c : P ⧸ N, Subgroup.zpowers (c * (QuotientGroup.mk x) * c⁻¹) =
        Subgroup.zpowers (QuotientGroup.mk x' : P ⧸ N)) →
    IsConj x x'

end G
end PadicSections

end
