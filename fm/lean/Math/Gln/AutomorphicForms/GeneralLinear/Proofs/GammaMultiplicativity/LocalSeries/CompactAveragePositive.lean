import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.CutoffVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LevelsAndContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactMeasurePositive
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity

theorem main : ReductionTheory.ReductionTheoryDef3 → ReductionTheory.ReductionTheoryDef5 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → IndicatorMeanNeZero := by
  intro hom _ hbas hcmp k _ _ _ u m A t ht hA h1
  have C := hcmp k m
  have hK := GeneralLinearForms.Proofs₂.BigCellSupportInduction.kl_nhd (n := m) (v := u) (hbas k) t ht
  have hfin := GeneralLinearForms.Proofs₂.FactorisationAtPlaces.B0_fin (hom k m) C
  have hpos := GeneralLinearForms.Proofs₂.FactorisationAtPlaces.B0_pos (k := k) (m := m) C
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro h hh
    have e : (fun x => h⁻¹ * x) ⁻¹' (PrincipalCongruenceSubgroup₉ u m t) ∈ 𝓝 h := by
      apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      simpa using hK
    refine mem_of_superset e fun x hx => ?_
    have := (hA h _ hx).2 hh
    simpa using this
  have hS : MeasurableSet (gv u ⁻¹' A : Set (G k m)) := (hopen.preimage (C.cont.2.2 u)).measurableSet
  have hint : ∫ y in B0 k m, (if gv u y ∈ A then (1 : ℂ) else 0) ∂Measure.haar = (((Measure.haar : Measure (G k m)) (gv u ⁻¹' A ∩ B0 k m)).toReal : ℂ) := by
    have : (fun y : G k m => if gv u y ∈ A then (1 : ℂ) else 0) = (gv u ⁻¹' A).indicator (fun _ => (1 : ℂ)) := by
      funext y; simp [Set.indicator]
    rw [this, integral_indicator hS, Measure.restrict_restrict hS, setIntegral_const]
    simp [Measure.real]
  unfold mK
  rw [hint]
  have hn : gv u ⁻¹' A ∩ B0 k m ∈ 𝓝 (1 : G k m) := by
    refine inter_mem ((hopen.preimage (C.cont.2.2 u)).mem_nhds ?_) (GeneralLinearForms.Proofs₂.FactorisationAtPlaces.B0_nhd C)
    show gv u 1 ∈ A
    rwa [map_one]
  have hp : 0 < (Measure.haar : Measure (G k m)) (gv u ⁻¹' A ∩ B0 k m) := Measure.measure_pos_of_mem_nhds _ hn
  have hf : (Measure.haar : Measure (G k m)) (gv u ⁻¹' A ∩ B0 k m) < ⊤ := (measure_mono Set.inter_subset_right).trans_lt hfin
  refine div_ne_zero ?_ ?_
  · exact_mod_cast (ENNReal.toReal_pos hp.ne' hf.ne).ne'
  · exact_mod_cast (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'

end GeneralLinearForms.Proofs₂.CompactMeasurePositive
