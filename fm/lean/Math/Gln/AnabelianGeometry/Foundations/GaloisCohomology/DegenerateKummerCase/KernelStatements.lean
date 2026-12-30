import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelAtLevel

noncomputable section

namespace PadicSections
namespace G

def KummerKerClosedInFieldElement : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
      (∀ x ∈ D.Omm m, ∀ y ∈ D.Omm m, x ≠ 0 → y ≠ 0 → HE.InKummerKernel p l D m x g →
        HE.InKummerKernel p l D m y g → HE.InKummerKernel p l D m (x * y) g) ∧
      (∀ x ∈ D.Omm m, x ≠ 0 → HE.InKummerKernel p l D m x g → HE.InKummerKernel p l D m x⁻¹ g) ∧
      (∀ x ∈ D.Omm m, x ≠ 0 → ∀ N, 1 ≤ N → HE.InKummerKernel p l D m (x ^ N) g → HE.InKummerKernel p l D m x g) ∧
      (∀ c ∈ D.Omm m, c ∈ HE.algebraicConstants p D → c ≠ 0 → HE.InKummerKernel p l D m c g)

def KummerKerClosedInGroupElement : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ x ∈ D.Omm m, x ≠ 0 →
      (∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        ∀ h ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        HE.InKummerKernel p l D m x g → HE.InKummerKernel p l D m x h → HE.InKummerKernel p l D m x (g * h)) ∧
      (∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        HE.InKummerKernel p l D m x g → HE.InKummerKernel p l D m x g⁻¹) ∧
      (∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup, ∀ N, 1 ≤ N →
        HE.InKummerKernel p l D m x (g ^ N) → HE.InKummerKernel p l D m x g) ∧
      (∀ s ∈ (D.Km m).fixingSubgroup, ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        HE.InKummerKernel p l D m x g → HE.InKummerKernel p l D m x (s * g * s⁻¹))

def KummerKerLevelIndependent : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m m', m ≤ m' → ∀ x ∈ D.Omm m, x ≠ 0 →
      ∀ g ∈ HE.barPart (K := K) p (D.Km m').fixingSubgroup,
        (HE.InKummerKernel p l D m x g ↔ HE.InKummerKernel p l D m' x g)

def AlgebraicIndependentCardBound : Prop :=
  ∀ (F : Type) [Field F] (s : Finset F),
    (∀ x : F, ∃ P : Polynomial F, P ≠ 0 ∧ (∀ i, P.coeff i ∈ Subfield.closure (s : Set F)) ∧
      P.eval x = 0) →
    ∀ (r : ℕ) (x : Fin r → F), AlgebraicIndependent (⊥ : Subfield F) x → r ≤ s.card

end G
end PadicSections
