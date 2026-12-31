import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def ExistsSimplePoleOverGoodPlace : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (T : Set M.SpecialFibrePlace), T.Finite → (∀ v, ¬ M.Gd v → v ∈ T) →
  ∀ (Q : HPlace Ω F) (w : M.SpecialFibrePlace), M.Gd w → M.PlaceReducesTo₂ Q w →
    ∃ (ph : F) (E : HDiv Ω F) (e : HDiv κ (M.Fb w.1)), IsPrincipalDivisorOf ph E ∧ IsPrincipalDivisorOf (M.red w.1 ph) e ∧ (∀ j, ph ∈ M.V j) ∧
      E Q = -1 ∧ (∀ R, R ≠ Q → E R < 0 → ∀ v, M.PlaceReducesTo₂ R v → v ∉ T) ∧ e w.2 = -1 ∧
      (∀ j, j ≠ w.1 → M.red j ph = 0) ∧ ∀ v ∈ T, v ≠ w → v.1 = w.1 → Val v.2 (M.red v.1 ph) 0

end PadicSections.G.LocalCurveModels
