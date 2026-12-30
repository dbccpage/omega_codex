import Mathlib

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.AS

def hd {τ R : Type} [CommRing R] (α : τ →₀ ℕ) (g : MvPolynomial τ R) : MvPolynomial τ R :=
  (aeval (fun i => (C (X i) + X i : MvPolynomial τ (MvPolynomial τ R))) g).coeff α
def l1 {τ : Type} (g : MvPolynomial τ ℤ) : ℕ := ∑ m ∈ g.support, (g.coeff m).natAbs
def Low {τ : Type} (κ C : ℕ) (g : MvPolynomial τ ℤ) : Prop :=
  (∀ i, g.degreeOf i ≤ κ ^ C) ∧ ∀ m, |(g.coeff m : ℝ)| ≤ Real.exp (κ ^ C)
def HasSmallDegreeAndCoefficients {τ : Type} (d : ℕ) (g : MvPolynomial τ ℤ) : Prop := g.totalDegree ≤ d ∧ (l1 g : ℝ) ≤ Real.exp d
def GaussianCentreCondition (z : ℂ) : Prop := ∃ g : GaussianInt, z = g

end MumfordTateTateForms.AS
