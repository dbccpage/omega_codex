import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.Statements

noncomputable section

namespace PadicSections
namespace G

def EvalSeparableAlmostAllPlaces : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K), HE.DensityEvaluationRootConditions p l D →
    ∀ P : Polynomial D.Om, P.Separable → ∀ i0, (∀ n, P.coeff n ∈ D.R i0) →
      HE.AA D fun u => (HE.evPoly D i0 u P).Separable

def RootCountTransferAtPlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E E' : Type) [Field E] [Field E'] [CharP E p] [CharP E' p]
    [IsAlgClosed E] [IsAlgClosed E'] (W : ValuationSubring E) (j : E → E'),
    Set.BijOn j {a | ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a} {a | ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a} →
    (∀ a ∈ {a : E | ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a}, ∀ b ∈ {a : E | ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a},
      j (a + b) = j a + j b ∧ j (a * b) = j a * j b) →
    ∀ (F Q : Polynomial E) (G : Polynomial E'), F.Monic → G.Monic → G.Separable →
      F.natDegree = G.natDegree →
      (∀ k, ∃ r, 1 ≤ r ∧ Q.coeff k ^ (p ^ r) = Q.coeff k) → (∀ k, j (Q.coeff k) = G.coeff k) →
      (∀ k, W.valuation (F.coeff k - Q.coeff k) < 1) →
      ∀ (x : E ≃+* E) (n : ℕ), (∀ a, x a ∈ W ↔ a ∈ W) →
      (∀ a ∈ W, W.valuation (x a - a ^ (p ^ n)) < 1) → F.map (x : E →+* E) = F →
      {α | F.eval α = 0 ∧ x α = α}.ncard = {y | y ^ (p ^ n) = y ∧ G.eval y = 0}.ncard

end G
end PadicSections

end
