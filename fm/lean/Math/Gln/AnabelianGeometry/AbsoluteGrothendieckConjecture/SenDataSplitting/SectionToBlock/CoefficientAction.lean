import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.Restriction

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem coefficientAction_map_es (σ : CC →+* CC) (y : CC) : PowerSeries.map σ (es y) = es (σ y) := by
  ext n
  simp only [es, PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_mul, map_pow,
    RingHom.map_rat_algebraMap]

theorem coefficientAction_rescale_es (a y : CC) : PowerSeries.rescale a (es y) = es (a * y) := by
  ext n
  simp only [es, PowerSeries.coeff_rescale, mul_pow]
  ring

theorem prod_es_eq_es_sum {ι : Type*} (s : Finset ι) (x : ι → CC) : ∏ j ∈ s, es (x j) = es (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expSeries_zero₅]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, expSeries_add₅]

theorem binomial_eq_subst_padicBinomialSeries (h0 : ℤ_[p] →+* CC) (a : ℤ_[p]) :
    padicBinomialSeries₂ h0 a = PowerSeries.subst (MvPowerSeries.X (0 : Fin 1)) (padicBinomialSeries₃ h0 a) := by
  ext e
  rw [PowerSeries.coeff_subst_single, coeff_padicBinomialSeries]
  have : e = Finsupp.single 0 (e 0) := by
    refine Finsupp.ext fun i => ?_
    fin_cases i; simp
  rw [if_pos this]
  simp [padicBinomialSeries₃]

theorem subst_bin (h0 : ℤ_[p] →+* CC) (a : ℤ_[p]) (g : PowerSeries CC)
    (hg0 : PowerSeries.constantCoeff g = 0) :
    MvPowerSeries.subst (fun _ : Fin 1 => g) (padicBinomialSeries₂ h0 a) = (padicBinomialSeries₃ h0 a).subst g := by
  have hb : MvPowerSeries.HasSubst (fun _ : Fin 1 => g) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => hg0
  rw [binomial_eq_subst_padicBinomialSeries, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (0 : Fin 1)).const hb,
    MvPowerSeries.subst_X hb]
  rfl

theorem subst_es_sub_one_map_pw {h : ℕ} (h0 : ℤ_[p] →+* CC) (y : Fin h → CC) (j : Fin h) (a : ℤ_[p]) :
    MvPowerSeries.subst (fun i => es (y i) - 1) (MvPowerSeries.map h0 (onePlusXPadicPow p j a)) = es (h0 a * y j) := by
  have hc : ∀ i, PowerSeries.constantCoeff (es (y i) - 1) = 0 := fun i => by
    rw [map_sub, binomial_constantCoeff_es, map_one, sub_self]
  have hb : MvPowerSeries.HasSubst (fun i => es (y i) - 1) := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  have hX : MvPowerSeries.HasSubst (fun _ : Fin 1 => (MvPowerSeries.X j : padicIntMvPowerSeries p h)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X j
  have hX' : MvPowerSeries.HasSubst (fun _ : Fin 1 => (MvPowerSeries.X j : MvPowerSeries (Fin h) CC)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X j
  have hm : MvPowerSeries.map h0 (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a) = padicBinomialSeries₂ h0 a := by
    ext I; simp [coeff_padicBinomialSeries, MvPowerSeries.coeff_map]
  unfold onePlusXPadicPow
  rw [MvPowerSeries.map_subst hX, hm]
  simp only [MvPowerSeries.map_X]
  rw [MvPowerSeries.subst_comp_subst_apply hX' hb, MvPowerSeries.subst_X hb, subst_bin _ _ _ (hc j),
    binomialSeries_subst_es_sub_one]

end
end AbsoluteGrothendieck.W71.Pn
