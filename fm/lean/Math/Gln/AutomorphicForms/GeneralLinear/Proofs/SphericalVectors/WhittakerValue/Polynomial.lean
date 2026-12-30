import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue

open Polynomial Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerValuePolynomial
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SphericalVectors

theorem main : CasselmanShalikaUnitTorus → UnitTorusZariskiDense → LaurentPolynomialZariskiExt → PositiveRootProductIsLaurent → CasselmanShalikaTorus := by
  intro hU hz hE hP n Q Ω K₀ hQ hL hC hF
  refine hE n {x | ∀ i, ‖x i‖ = 1} Ω (fun β => K₀ * PositiveRootProduct Q β) (hz n) ?_ hL (hP n Q K₀) ?_
  · intro x hx i h0
    have := hx i
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · intro x hx
    exact hU n Q Ω K₀ hQ hC hF x hx

end GeneralLinearForms.Proofs₂.WhittakerValuePolynomial
