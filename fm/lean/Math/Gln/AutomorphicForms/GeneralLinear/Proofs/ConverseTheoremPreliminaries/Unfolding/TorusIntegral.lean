import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.RootProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusIntegralBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.TorusIntegralRootProduct

theorem main : St_base → GaugeTorusIntegralConverges := by
  intro hB k _ _ _ m e he
  have hb := hB.bas
  have hl := hB.ln
  have hz := hB.z1
  choose N hN using fun j => hz k (e j) (he j)
  refine ⟨∑ j, N j, fun M => ?_⟩
  let f : Fin m → (Ad k)ˣ → ℝ≥0∞ := fun j a => ENNReal.ofReal (gz (∑ j, N j) M a.val * Real.exp (e j * ln a))
  have hfm : ∀ j, Measurable (f j) := fun j =>
    ((measurable_decayWeight_units (hb k) _ M).mul (Real.measurable_exp.comp (measurable_const.mul (hl k).cont.measurable))).ennreal_ofReal
  have hfin : ∀ j, ∫⁻ a, f j a ∂Measure.haar < ⊤ := fun j => lt_of_le_of_lt
    (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (gz_antitone_exponent (Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)) M a.val) (Real.exp_pos _).le)) (hN j M)
  have key : ∀ t : Fin m → (Ad k)ˣ, ENNReal.ofReal (∏ i, gz (∑ j, N j) M (rt t i).val * Real.exp (e i * ln (rt t i))) =
      ∏ i, f i (rt' t i) := by
    intro t
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (decayWeight_nonneg_adele _ _ _) (Real.exp_pos _).le)]
    rfl
  simp_rw [key]
  exact core Measure.haar f hfm hfin

end GeneralLinearForms.Proofs₂.TorusIntegralBound
