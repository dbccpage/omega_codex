import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.MatrixCoefficient.ZonalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixCoefficientProperties₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

theorem main : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.AdelicAnalysis.St_cmp → GeneralLinearForms.AdelicAnalysis.AllIdeleLogNormProperties → GeneralLinearForms.ReductionTheory.St_mat → GeneralLinearForms.ReductionTheory.ReductionTheoryDef3 →
    GeneralLinearForms.ReductionTheory.St_sl → GeneralLinearForms.SymmetricFunctions.St_cos → GeneralLinearForms.LocalSphericalIntegrals.LocalHaarMeasureProperties → GeneralLinearForms.LocalSphericalIntegrals.SphericalFunctionUniqueness → GeneralLinearForms.LocalSphericalIntegrals.GindikinKarpelevichZonal → GeneralLinearForms.MatrixZetaIntegrals.St_mc := by
  intro _ _ hc _ _ _ hsl hcos _ hsU hgk k _ _ _ n S M a φ hn hV
  have h := wv hV
  refine ⟨bc0 hsl hn h, matrixCoefficient_self_one_ne_zero hsl hn h hV.ne, matrixCoefficient_scalar_mul h, level_matrixCoefficient hV.lev.2, fun v hv => ?_⟩
  obtain ⟨hs, hp, -⟩ := hV.loc v hv
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨κ, -, hk⟩ := hgk k v n false ϖ hϖ
  obtain ⟨ω, hz, -⟩ := hk (a v) hs.1 hp
  exact ⟨ϖ, ω, hϖ, hz, matrixCoefficient_factor_zonal hsl hc hcos hsU hn h hs hϖ hp hz⟩

end GeneralLinearForms.Proofs₂.MatrixCoefficientProperties₂
