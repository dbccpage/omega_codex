import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Main

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) (D : Datum K)

def CompatibleCharacterDegree : Prop :=
  ∃ (m : ℕ) (xs : Finset D.Om), (∀ x ∈ xs, x ∈ D.Omm m ∧ x ≠ 0) ∧
    (∀ x ∈ xs, ∃ Xi : ℕ → GK K → Cl K,
      (∀ c, ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, Xi c g ^ (l ^ c) = 1) ∧
      (∀ c, ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, Xi (c + 1) g ^ l = Xi c g) ∧
      (∀ c, ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup,
        ∀ h ∈ barPart (K := K) p (D.Km m).fixingSubgroup, Xi c (g * h) = Xi c g * Xi c h) ∧
      (∀ c, ∃ N : Subgroup (GK K), IsOpen (N : Set (GK K)) ∧
        ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, g ∈ N → Xi c g = 1) ∧
      (∀ c, ∀ s ∈ (D.Km m).fixingSubgroup, ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup,
        Xi c (s * g * s⁻¹) = s (Xi c g)) ∧
      ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup,
        (InKummerKernel p l D m x g ↔ ∀ c, 1 ≤ c → Xi c g = 1)) ∧
    ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, IsProLElement l g →
      (∀ x ∈ xs, InKummerKernel p l D m x g) → ∀ y : D.Om, g • y = y

def DegreeUpgradesToCompatible : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : Datum K, DensityEvaluationRootConditions p l D → DegreeCondition p l D → CompatibleCharacterDegree p l D

def CompatibleDegreeReconstruction : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : Datum K, DensityEvaluationRootConditions p l D → HasStableValuationRing D ∨ CompatibleCharacterDegree p l D

theorem compatibleDegreeReconstruction_of_degreeUpgrades (h0 : E0) (hU : DegreeUpgradesToCompatible) : CompatibleDegreeReconstruction := by
  intro hC hN hH hH0 p l hp hl hpl ka K _ _ _ _ _ hK D hR
  rcases h0 hC hN hH hH0 p l hp hl hpl ka K hK D hR with h | h
  · exact Or.inl h
  · exact Or.inr (hU p l hp hl hpl ka K hK D hR h)

end G
end PadicSections
