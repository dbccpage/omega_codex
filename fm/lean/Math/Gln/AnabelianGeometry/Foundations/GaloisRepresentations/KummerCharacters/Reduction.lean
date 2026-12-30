import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.Main

namespace PadicSections
namespace G

open HE

theorem blockK_of_kummerCharacterHypotheses
    (h : ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
      ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
        B.IsFunField ka K → ∀ D : Datum K, DensityEvaluationRootConditions p l D → KummerCharacterHypotheses p l D) : BlockK := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR
  exact exists_kummerCharacters_of_hypotheses hR (h p l hp hl hpl ka K hK D hR)

def GaloisFixesCompositum : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : Datum K,
  DensityEvaluationRootConditions p l D → ∀ m b, ∀ g ∈ GLa l D m b, ∀ x ∈ LevelCompositumField l D m b, g • x = x

def KummerKernelCharacterCriterion : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : Datum K,
  DensityEvaluationRootConditions p l D → ∀ io ch, EmbeddingWithCharacters p l D io ch → ∀ m, ∀ x ∈ D.Omm m, x ≠ 0 →
    ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup,
      (InKummerKernel p l D m x g ↔ ∀ b, 1 ≤ b →
        ch m b x g ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)) = 1)

end G
end PadicSections
