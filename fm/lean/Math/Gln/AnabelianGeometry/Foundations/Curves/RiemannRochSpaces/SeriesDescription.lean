import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.PoleBoundCriterion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem riemannRochSpaceSeriesPoles_holds : RiemannRochSpaceSeriesPoles := by
  intro l f r' _ k ρ R Ω κ _ _ _ P b S' F' _ _ M' τ' X' m x E hE
  have hc := PoleBoundCriterion.mem_A_and_mul_monomial_mem_B_iff X' m hE
  unfold ExpansionIsSectionAtLevel IsTwistedSectionAtLevel
  unfold D0
  rw [← hc]
  simp only [Pi.one_apply, mul_one]
  exact ⟨fun h => ⟨h.1 0, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩

end PadicSections.G.LocalCurveModels.Q
