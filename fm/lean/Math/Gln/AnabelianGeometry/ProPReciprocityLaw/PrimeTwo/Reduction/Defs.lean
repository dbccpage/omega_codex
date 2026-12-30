import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Fock

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Family Reduction.Fock

variable {K : Type} [NormedField K] (ι : ℂ →+* K) {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ)

def thetaAbs (x : Fin (g + g) → ℚ) : ℝ := ‖ι (theta Ω (toReal x))‖

def GoodReduction : Prop :=
  ∀ x y, ∃ n : Fin (g + g) → ℤ, thetaAbs ι Ω y ≤ thetaAbs ι Ω (x + (3⁻¹ : ℚ) • (Int.cast ∘ n))

def thetaSup : ℝ := ⨆ x, thetaAbs ι Ω x

def weylTheta (a : Fin (g + g) → ℚ) : (Fin (g + g) → ℝ) → ℂ :=
  weyl (riemannForm ℚ g) (toReal a) (theta Ω)

def neronWeight (x : Fin (g + g) → ℝ) : ℝ := (⨆ a, ‖ι (weylTheta Ω a x)‖) / thetaSup ι Ω

end MainClauses.AnabelianReciprocity.ProP.Two
