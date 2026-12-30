import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.Reduction

noncomputable section

namespace PadicSections
namespace G

def kummerKerAtLevel {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (m : ℕ) (x : D.Om) (g : HE.GK K)
    (b : ℕ) : Prop :=
  ∀ i, x ∈ D.R i → ∃ N, HE.OpenNormalIn (HE.GLa l D m b) N ∧ HE.AA D fun u =>
    ∀ ph ∈ HE.GLa l D m b, g⁻¹ * ph ∈ N → ∀ n, HE.Fr p ph u n →
      (D.ev i u x) ^ ((p ^ n - 1) / (HE.Qb l D b - 1) *
        ((HE.Qb l D b - 1) / l ^ padicValNat l (HE.Qb l D b - 1))) = 1

theorem kummerKerAtLevel_iff {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (m : ℕ) (x : D.Om)
    (g : HE.GK K) : HE.InKummerKernel p l D m x g ↔ ∀ b, 1 ≤ b → kummerKerAtLevel p l D m x g b := Iff.rfl

def DatumFieldHasCharP : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    CharP D.Om p

def KummerKerIffCharacterPow : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m b, 1 ≤ b → ∀ x ∈ D.Omm m, x ≠ 0 →
    ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
      (kummerKerAtLevel p l D m x g b ↔
        ch m b x g ^ ((HE.Qb l D b - 1) / l ^ padicValNat l (HE.Qb l D b - 1)) = 1)

end G
end PadicSections
