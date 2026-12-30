import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.Reduction

noncomputable section

namespace PadicSections
namespace G

def ExistsFrobeniusOnRootsOfUnity : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m', ∃ ph ∈ (D.Km m').fixingSubgroup, ∃ n, 1 ≤ n ∧
      ∀ (ω : HE.Cl K) (M : ℕ), 0 < M → Nat.Coprime M p → ω ^ M = 1 → ph ω = ω ^ (p ^ n)

def LiftingTheExponentStep : Prop :=
  ∀ l x : ℕ, l.Prime → 2 ≤ x → (if l = 2 then 4 else l) ∣ x - 1 →
    padicValNat l (x ^ l - 1) = padicValNat l (x - 1) + 1

def KummerCharacterOnCommutator : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ (m m' b : ℕ), m ≤ m' → 1 ≤ b → ∀ h ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
    ∀ w ∈ D.Omm m', w ≠ 0 → ∀ ζ : D.Om, IsPrimitiveRoot ζ l → h • w = ζ * w →
    ∀ γ ∈ HE.GLa l D m' b, ∀ v : HE.Cl K, v ^ (HE.Qb l D b - 1) = io ζ →
      ch m' b w (h⁻¹ * γ * h * γ⁻¹) = γ v / v

end G
end PadicSections
