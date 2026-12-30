import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusOfReduction.ReducedFunctions
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels

def RiemannRochSpaceReductionLifting : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (D : HDiv Ω F) (Db : ∀ i, HDiv κ (M.Fb i)), M.IsSupportedOverGoodPoints D →
  (∀ i W, Db i W = D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) → FiniteDimensional Ω (LSp D) →
  FiniteDimensional κ (GluedRiemannRochSpace M Db) →
  Module.finrank κ (GluedRiemannRochSpace M Db) ≤ Module.finrank Ω (LSp D) →
  ∀ g ∈ GluedRiemannRochSpace M Db, ∃ a ∈ LSp D, (∀ i, a ∈ M.V i) ∧ ∀ i, M.red i a = g i

end PadicSections.G.LocalCurveModels.X
