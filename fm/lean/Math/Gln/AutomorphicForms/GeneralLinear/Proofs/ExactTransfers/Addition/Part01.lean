import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Addition.Lemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_addD
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransfers_add
theorem main : ExactTransfers.IsobaricParameterRules → ExactTransfers.St_hlP → ExactTransfers.InfinitesimalAdditivityDescent := by
  intro hl hP K M _ _ _ _ _ h w ad
  refine addI_of hl fun a b A B C ha hb hc τ => ?_
  have e := (hl M).1 _ _ _ _ (h _ _ hc) (isobaric_condition_tensor hl hP w ad (h _ _ ha) (h _ _ hb)) (Eventually.of_forall fun v => tensor_map_pow _ _ _)
  have := congrFun e (ComplexEmbedding.lift M τ)
  simpa only [ComplexEmbedding.lift_comp_algebraMap] using this

end GeneralLinearForms.Proofs₂.ExactTransfers_addD
