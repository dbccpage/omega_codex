import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Neighbourhoods
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Levels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicGroupComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.AdelicAnalysis.St_cmp := by
  intro hB k _ _ n
  have B := hB k
  exact
  { cont := f_cont B
    ext := fun g h h0 hv => adelicGL_ext_components B h0 hv
    jE := components_infiniteEmbeddingGL B
    jF := components_finiteEmbeddingGL B
    ae := f_ae B
    ex := f_ex B
    ko := mem_integralGL_iff_norm_entries_le_one₂ B
    lev := fun S M φ hφ hS => f_lev B S M φ hφ hS
    nhd := fun U hU S => nhd_gen B (↑S) U hU
    nhd' := fun U hU => nhd_gen B Set.univ U hU
    opn := fun ε M hε => setOf_near_univ_mem_nhds_one B ε M hε }

end GeneralLinearForms.Proofs₂.AdelicGroupComponents
