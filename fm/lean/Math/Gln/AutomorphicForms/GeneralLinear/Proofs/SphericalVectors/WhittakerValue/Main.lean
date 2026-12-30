import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalWhittakerValue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.SphericalVectors

theorem main : NumberFieldPlaces.St_q1 → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → SphericalVectors.St_S → SphericalVectors.SphericalWhittakerConstantTerm → SphericalVectors.SphericalWhittakerFunctionalEquation → SphericalVectors.CasselmanShalikaTorus → SphericalVectors.St_cs := by
  intro q1 wy hS omF fe csP k _ _ v n c hU
  obtain ⟨K₀, h0, hC⟩ := omF k v n c hU
  refine ⟨K₀, h0, ?_⟩
  have hq : (1 : ℝ) < q v := by linarith [(q1 k).1 v]
  have hL : LPf (SphericalVectors.SphericalWhittakerValue (n := n) v c) := wy k v n c 1 (SphericalVectors.Sph v) hU.1 one_ne_zero (hS k v n).1 1
  exact csP n (q v) (SphericalVectors.SphericalWhittakerValue v c) K₀ hq hL hC (fe k v n c hU)

end GeneralLinearForms.Proofs₂.SphericalWhittakerValue₂
