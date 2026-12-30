import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.PencilStatements

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsGeneralHyperplaneSection {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n δ : ℕ} (θ : Fin n → Ω) (y : Fin δ → Fin n → Ω) : Prop :=
  AlgebraicIndependent ℂ_[p] θ ∧
  (∀ i, y i ≠ 0 ∧ ∑ j, θ j * y i j = 0 ∧ Algebra.trdeg ℂ_[p] (L0.Rat p (y i)) = 1) ∧
  (∀ (i i' : Fin δ) (la : Ω), y i = la • y i' → i = i') ∧
  ∃ (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (c : Ω), c ≠ 0 ∧ polynomialInSecondVariables p Ch θ = linProd c y

def IsChowFormOfSet {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (θ : Fin n → Ω) (V : (Fin n → Ω) → Prop) (δ : ℕ)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) Ch (δ, δ) ∧
  (∀ f : MvPolynomial (Fin n) ℂ_[p], MvPolynomial.rename Sum.inl f ∣ Ch → IsUnit f) ∧
  ∃ (c : Ω) (y : Fin δ → Fin n → Ω), c ≠ 0 ∧ (∀ i, V (y i)) ∧
    (∀ y', V y' → ∃! i, ∃ la : Ω, y' = la • y i) ∧ polynomialInSecondVariables p Ch θ = linProd c y

def ChowFormExists : Prop := ∀ (CC : Type) [Field CC] [IsAlgClosed CC] [Algebra ℂ_[p] CC] (n δ : ℕ) (θ : Fin n → CC)
    (Y : Fin δ → Fin n → CC) (V : (Fin n → CC) → Prop), IsGeneralHyperplaneSection p θ Y →
    (∀ y, V y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : CC), y = la • Y i) →
    (∀ y, V y → Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
      ∀ y' : Fin n → CC, y' ≠ 0 → Spec p y y' → ∑ j, θ j * y' j = 0 → V y' ∧ Spec p y' y) ∧
    ∃ Ch, IsChowFormOfSet p θ V δ Ch ∧
      (∃ c0 : ℂ_[p], c0 ≠ 0 ∧ MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch) ∧
      (∀ δ' Ch', IsChowFormOfSet p θ V δ' Ch' → δ' = δ ∧ ∃ c : ℂ_[p], Ch' = MvPolynomial.C c * Ch) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin n → Ω),
        (polynomialInSecondVariables p Ch t = 0 ↔ ∃ y, V y ∧ ∀ y' : Fin n → Ω, Spec p y y' → ∑ j, t j * y' j = 0) ∧
        (polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin n → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
          ∀ y' : Fin n → Ω, y' ≠ 0 →
            ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ ∃ y0, V y0 ∧ Spec p y0 y'))

end
end AbsoluteGrothendieck.CrossedProductTowers
