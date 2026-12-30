import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.BumpTestFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyInvertibleBallTestFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction GeneralLinearForms.CayleyRelation
open GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → MatrixZetaIntegrals.St_mc → MatrixZetaIntegrals.St_arch → MatrixZetaIntegrals.St_A → ReductionTheory.St_vol → ReductionTheory.ReductionTheoryDef3 → ExistsTestFunctionZetaNonzero := by
  intro _ hcmp hln hmc _ _ hvol hom k _ _ _ n S M g φ σ₁ hn hV
  have hMc := hmc k n S M g φ hn hV
  obtain ⟨c, A, _, hvol⟩ := hvol k n
  have mdU : IsModulus₂ Set.univ M := ⟨hV.lev.1.1, hV.lev.1.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩
  obtain ⟨hmeas, _, _⟩ := hvol (1 / 2) M (by norm_num) le_rfl mdU
  obtain ⟨δ, hδ, hs⟩ := unitBall (k := k) (n := n)
  obtain ⟨b, hb, hd, w₀, hw₀⟩ := core' (hcmp k n) (hom k n) (hln k) (TranslatedInnerProduct φ φ) hMc.bc hMc.one M hV.lev.1.2.1 hMc.lev (measurableSet_UN_of_measurableSet_Near (hcmp k n) hmeas) δ hδ
  exact ⟨_, tf b hb hs, far _ hd w₀ hw₀ σ₁⟩

end GeneralLinearForms.Proofs₂.CayleyInvertibleBallTestFunction
