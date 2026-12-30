import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.CommonVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalVectorsSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SphericalVectors

theorem main : LocalIntertwining.St_prj → LocalZetaFunction.ClassClosedUnderSpan → St_rel → TranslateSpanKeepsParameters → St_mv := by
  intro hp hc hr hs k _ _ _ _ v f p φ h1 h2
  obtain ⟨p', hm, h0, hrel⟩ := hp k v f p φ h1 h2
  exact ⟨p', hm, hc k f φ p' {v} h2 hm h0, hr k f.n v p p' hrel, fun u hu => hs k f.n {v} φ p' hm u (by simpa using hu)⟩

end GeneralLinearForms.Proofs₂.SphericalVectorsSecondPart
