import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.LinearChange
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Fubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.SumOfVariables

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicAverages
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : St_bas → St_box → St_sa → St_mu → St_avg := by
  intro _ hbox hsa hmu k _ _ _ ι _
  obtain ⟨hex, hm, hb, -, -, -⟩ := hsa k
  obtain ⟨hH, h1, -⟩ := hmu k
  have := hH
  have hc : ∀ R : ℝ, IsCompact (box (k := k) R) := hbox k
  have : (muP k ι).IsAddHaarMeasure := by unfold muP; infer_instance
  exact
  { haar := this
    prob := ⟨by rw [Measure.restrict_apply_univ]; exact measure_fundamentalDomain_pi_eq_one h1⟩
    dom := isAddFundamentalDomain_of_existsUnique (mDD hm).nullMeasurableSet (existsUnique_rational_add_mem_fundamentalDomain_pi hex)
    int := fun F hF => by obtain ⟨K, hK, hDK⟩ := isCompact_of_domain_subset_box (ι := ι) hb hc; exact iOn hF hK hDK
    le := le1 h1
    shift := fun F y _ hP => shift1 hex hm F y hP
    lin := fun F γ _ hP => average_comp_mulVec_rational hex hm h1 F γ hP
    cont := fun X _ _ F hF => continuous_average_parameter h1 hm hb hc X F hF
    swap := fun κ _ F hF => average_average_swap hb hc κ F hF
    sum := fun κ κ' _ _ e F hF => average_sumIndex_eq_iterated hb hc κ κ' e F hF }

end GeneralLinearForms.Proofs₂.AdelicAverages
