import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.PencilStatements

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ChowFormGaussHyperplaneBound : Prop := ∀ (n g δ : ℕ) (Ch : BigradedPolynomial p n) (G : GaussField₂ p g) (w : Fin g → Fin n → ℂ_[p]) (l : Fin n → ℂ_[p])
    (C1 : ℝ), SplitsOnHyperplanes p G.CC δ Ch → (∀ y : Fin n → ℂ_[p], Supp p Ch y → (∀ j, ap p (w j) y = 0) → y = 0) →
    (∀ y : Fin n → G.CC, Supp p Ch y → ∑ j, G.θ j * ap p (w j) y = 0 →
      ‖ap p l y‖ ≤ C1 * ‖fun j => ap p (w j) y‖) →
    ∀ y : Fin n → ℂ_[p], Supp p Ch y → ‖ap p l y‖ ≤ C1 * ‖fun j => ap p (w j) y‖

end
end AbsoluteGrothendieck.CrossedProductTowers
