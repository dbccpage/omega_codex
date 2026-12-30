import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DiscPlacesInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem GdQ_holds : GdQ := by
  intro l f r' _ k ρ R Ω κ _ _ _ P b S' F' _ _ M' τ' X' j j' h
  have h0 : ‖b.j 0‖ < 1 := by simp
  exact (DeL.discPlace_injective X' h0 h0 h).1

end PadicSections.G.LocalCurveModels.Q
