import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.DatumClass

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B FrattiniFrame

def H8' : Prop := ∀ p G : ℕ, p.Prime → ∃ m, 1 ≤ m ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Algebra k L],
  PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ g ≤ G, IsGenus k L (g : ℕ) →
  ∀ d, 1 ≤ d → ∀ s : ConstantPreservingAut₃ k L, (∀ a, s.σ (algebraMap k L a) = algebraMap k L (a ^ p ^ d)) →
    (∀ x : L, {y | ∃ t : ℕ, (⇑s.σ)^[t] x = y}.Finite) → ∃ γ ≤ 2 * G, Nat.card (Pic0Tors k L p) = p ^ γ ∧ ∀ e, 1 ≤ e →
    DworkCongruentTo p (fun j => ({V : HPlace k L | (HPlace.push s)^[j * (m * e)] V = V}.ncard : ℤ)) (1 - γ)
def K1' : Prop := ForAllPGroupCoverClasses fun Φ c Γ _ r C cl => ∀ (H : Subgroup Γ) (C₁ : Sp c.amb) (cl₁ : ∀ i, PointedCover Φ Γ r 2 ![⊥, H] i → C₁.Y i), IsCoverClassSpace c C₁ cl₁ →
  ∀ π : ∀ i, C₁.Y i → C.Y i, (∀ i q₁ q, q.μ = q₁.μ → q.W 0 = q₁.W 0 → π i (cl₁ i q₁) = cl i q) → ∃ m N : ℕ, 1 ≤ m ∧
    ∀ i q, IsSurjectiveUnramifiedAtBasePoint q → ∀ ξ : Φ.FrobeniusExponentPair i, C.fr ξ (cl i q) = cl i q → ∃ γ ≤ N, prk Φ q.μ H = Φ.p ^ γ ∧
      DworkCongruentTo Φ.p (fun j => fb (C₁.fr ξ) (π i) (j * m) (cl i q)) (1 - γ)
def FrobeniusExponentFirstImplication : Prop := H0a → H0b → H8' → H2t → K1'
def FrobeniusExponentSecondImplication : Prop := H0 → G1 → G2 → G3 → G4 → H2' → H2m → K1' → K2

end FixedPointSeriesCongruence
end G
end PadicSections
