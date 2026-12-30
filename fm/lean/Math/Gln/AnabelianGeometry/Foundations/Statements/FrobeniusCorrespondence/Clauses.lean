import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.FieldMaps

noncomputable section

namespace PadicSections
namespace G

def ConstantsEmbeddingExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∃ e1, HE.IsConstantFieldEmbedding p D e1

def bivariateTransport {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K} (e1 : D.Om → HE.RatFuncZModClosure p)
    (P : Polynomial (Polynomial D.Om)) : Polynomial (HE.RatFuncZModClosure p) :=
  ∑ n ∈ P.support, Polynomial.monomial n ((HE.cMapE1 p D e1 (P.coeff n)).eval (HE.cX p))

def CIsLevel {p l : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) (m : ℕ)
    (H : Subgroup (HE.GK K)) (k0 : Set D.Om) : Prop :=
  (∃ m' b, m ≤ m' ∧ H = HE.GLa l D m' b ∧ k0 = HE.LevelConstants p l D m' b) ∨
    (H = (D.Km m).fixingSubgroup ∧ k0 = HE.CkP p D)

def RootC1 : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ H k0, CIsLevel (p := p) (l := l) D m H k0 →
    ∀ P₀ : Polynomial (Polynomial D.Om), P₀.Monic → (∀ n i, (P₀.coeff n).coeff i ∈ k0) →
      (bivariateTransport e1 P₀).Separable →
      ∃ N, HE.OpenNormalIn H N ∧ ∀ g g' x x', g ∈ H → g⁻¹ * g' ∈ N →
        (g, x) ∈ HE.PartnerPairLimitSet p D e1 t H k0 → (g', x') ∈ HE.PartnerPairLimitSet p D e1 t H k0 →
        {α | (bivariateTransport e1 P₀).eval α = 0 ∧ x α = α}.ncard =
          {α | (bivariateTransport e1 P₀).eval α = 0 ∧ x' α = α}.ncard

def RootC2 : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → 1 ≤ b →
    ∀ P₀ Bp : Polynomial (Polynomial D.Om), P₀.Monic →
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b ∧ (Bp.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) →
      (bivariateTransport e1 P₀).Separable → (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0) →
    ∀ om : (HE.rootsField D.Om l b)ˣ →* ℂˣ,
      ∃ N, HE.OpenNormalIn (HE.GLa l D m' b) N ∧ ∃ Th : HE.GK K → ℂ,
        HE.DiffChar (HE.GLa l D m' b) N Th ∧
        ∀ g x, (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b →
        ∀ e, HE.IsFactorialSplittingExponent p P₀.natDegree (HE.Qb l D b) e →
        ∀ w : HE.RatFuncZModClosure p → HE.RatFuncZModClosure p, (∀ α, (bivariateTransport e1 P₀).eval α = 0 →
            w α ^ (HE.Qb l D b - 1) = (bivariateTransport e1 Bp).eval α) →
        ∀ zf : HE.RatFuncZModClosure p → (HE.rootsField D.Om l b)ˣ,
          (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (x ^ e) α = α →
            e1 ((zf α : HE.rootsField D.Om l b) : D.Om) = (x ^ e) (w α) / w α) →
          Th g = ∑ᶠ α ∈ {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x ^ e) α = α}, ((om (zf α) : ℂˣ) : ℂ)

def RatFuncGaloisGroupTorsionFree : Prop := ∀ (p : ℕ) [Fact p.Prime], ∀ g : HE.RatFuncZModGaloisGroup p, ∀ n : ℕ, 1 ≤ n → g ^ n = 1 → g = 1

def LevelZeroDatumExists : Prop :=
  RatFuncGaloisGroupTorsionFree → RootC1 → RootC2 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∃ MD, HE.CoDat p l D io ch t m e1 MD

def LevelCorrespondenceBasic : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ MD, HE.CoBasic p l D io ch t m e1 MD

def LevelZeroFibreConjugates : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ MD, HE.CoConj0 p l D io ch t m e1 MD

def LevelConjugacyCompatibility : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ MD, HE.CoLev p l D io ch t m e1 MD

def FrobeniusCorrespondenceProLClause : Prop :=
  RootC1 → RootC2 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ MD, HE.InducedCharacterClause p l D io ch t m e1 MD

def FrobeniusCorrespondenceLevelClause : Prop :=
  RootC1 → RootC2 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ MD, HE.CoBasic p l D io ch t m e1 MD → HE.CoLev p l D io ch t m e1 MD →
      HE.InducedCharacterClause p l D io ch t m e1 MD → HE.OneClassPerLevelClause p l D io ch t m e1 MD

def KummerCharacterIdentity : Prop :=
  RootC1 → RootC2 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ MD, HE.CoStar p l D io ch t m e1 MD

theorem hasCorrespondenceDatum_of_leaves (hN3 : RatFuncGaloisGroupTorsionFree) (hR1 : RootC1) (hR2 : RootC2) (h1 : ConstantsEmbeddingExists) (hD : LevelZeroDatumExists) (hB : LevelCorrespondenceBasic) (h0 : LevelZeroFibreConjugates) (hL : LevelConjugacyCompatibility)
    (h2 : FrobeniusCorrespondenceProLClause) (h3 : FrobeniusCorrespondenceLevelClause) (hS : KummerCharacterIdentity) :
    ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
      ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
        B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
        ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
      HE.HasCorrespondenceDatum p l D io ch t m := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc
  obtain ⟨e1, he1⟩ := h1 p l hl hpl ka K hK D hR io ch hKo m t ht htc
  obtain ⟨MD, hMD⟩ := hD hN3 hR1 hR2 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1
  have hb := hB p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 MD
  have hlv := hL p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 MD
  have hc2 := h2 hR1 hR2 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 MD
  exact ⟨e1, MD, he1, hMD, hb, h0 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 MD, hlv, hc2,
    h3 hR1 hR2 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 MD hb hlv hc2,
    hS hR1 hR2 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 MD⟩

theorem blockC_of_leaves (hN3 : RatFuncGaloisGroupTorsionFree) (hR1 : RootC1) (hR2 : RootC2) (h1 : ConstantsEmbeddingExists) (hD : LevelZeroDatumExists)
    (hB : LevelCorrespondenceBasic) (h0 : LevelZeroFibreConjugates) (hL : LevelConjugacyCompatibility) (h2 : FrobeniusCorrespondenceProLClause) (h3 : FrobeniusCorrespondenceLevelClause) (hS : KummerCharacterIdentity) : BlockC :=
  hasCorrespondenceDatum_of_leaves hN3 hR1 hR2 h1 hD hB h0 hL h2 h3 hS

end G
end PadicSections

end
