import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.FiniteOverTranscendental
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.IntegralPrimitiveElement
noncomputable section
open IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem existsIntegralPrimitiveElement_holds : ExistsIntegralPrimitiveElement := by
  intro l _ Ω κ F _ _ _ _ b M
  obtain ⟨⟨hFG, ⟨x0, hx0, halg⟩, -⟩, ht, -⟩ := M.ff
  haveI : FiniteDimensional Ω⟮M.t⟯ F := finiteDimensional_adjoin_of_transcendental₂ hFG x0 hx0 halg M.t ht
  haveI : CharZero Ω := RingHom.charZero b.j
  haveI : CharZero Ω⟮M.t⟯ := charZero_of_injective_algebraMap (algebraMap Ω Ω⟮M.t⟯).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element Ω⟮M.t⟯ F
  obtain ⟨x, P, h1, h2, h3, h4⟩ := exists_primitive_element_integral_over_polynomial M.t y hy
  exact ⟨x, P, h1, h2, h3, h4⟩

end PadicSections.G.LocalCurveModels
