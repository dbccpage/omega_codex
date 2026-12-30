import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Classes.BumpExistence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaBumpTestFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → MatrixZetaIntegrals.St_mc → MatrixZetaIntegrals.St_arch → MatrixZetaIntegrals.St_A → ReductionTheory.St_vol → ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.AllIdeleLogNormProperties → ZetaFactorEntireNonzero := by
  intro _ hcmp hmc _ _ hvol hom hln k _ _ _ n S M g φ hn hV
  have hMc := hmc k n S M g φ hn hV
  obtain ⟨c, A, _, hvol⟩ := hvol k n
  have mdU : IsModulus₂ Set.univ M := ⟨hV.lev.1.1, hV.lev.1.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩
  obtain ⟨hmeas, _, _⟩ := hvol (1 / 2) M (by norm_num) le_rfl mdU
  exact core (hcmp k n) (hom k n) (hln k) (TranslatedInnerProduct φ φ) hMc.bc hMc.one M hV.lev.1.2.1 hMc.lev (measurableSet_UN_of_measurableSet_Near (hcmp k n) hmeas)

end GeneralLinearForms.Proofs₂.LocalZetaBumpTestFunction
