import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.SenOperatorModule

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.A AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology

noncomputable section

theorem cyclotomicCharPadicInt_eq_chi (p : ℕ) [Fact p.Prime] (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) :
    cyclotomicCharPadicInt p σ = inertiaCyclotomicCharVal p σ := rfl

theorem Ui_one_of_galData (p : ℕ) [Fact p.Prime] {R : ℕ} {H0 : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)}
    {U : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isSenGaloisData p R H0 U) :
    senCocycleMatrixCp p U 1 = 1 := by
  show (U 1).map (MvPowerSeries.map (rankOneBaseCp p).ι) = 1
  rw [hG.2.1]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem Ui_mul_eq_mul_map_act (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) {R : ℕ}
    {H0 : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)}
    {U : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isSenGaloisData p R H0 U)
    (σ τ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (hσ : σ ∈ H0) (hτ : τ ∈ H0) :
    senCocycleMatrixCp p U (σ * τ) = senCocycleMatrixCp p U σ * (senCocycleMatrixCp p U τ).map ((multFormalGroupFunctions p hp3).act σ) := by
  show (U (σ * τ)).map (MvPowerSeries.map (rankOneBaseCp p).ι) = _
  rw [hG.2.2.1 σ hσ τ hτ]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply]
  show (MvPowerSeries.map (rankOneBaseCp p).ι (∑ k, U σ i k *
      binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ) (U τ k j)) : MvPowerSeries (Fin 1) ℂ_[p]) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  exact congrArg₂ (· * ·) rfl (cocycleVectorAction_map p hp3 σ _).symm

theorem Ui_sub_one_apply (p : ℕ) [Fact p.Prime] {R : ℕ}
    (U : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)
    (i j : Fin R) :
    senCocycleMatrixCp p U σ i j - (1 : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) i j =
      MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j) :=
  cocycleBaseChangeCp_sub_one p (fun _ => U σ) 0 i j

theorem existsSenModuleOfTilt_of_operator_of_jet (hO1 : ExistsSenOperatorOfTilt) (hJ : JetConditionOfTilt) : ExistsSenModuleOfTilt := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R H0 U hG
  obtain ⟨H, T, n2, c, hHo, hHle, hTm, hTs, hn2, hTb, hPin⟩ := hO1 p hp3 Cb TD R H0 U hG
  obtain ⟨n5, hn5, hJ5⟩ := hJ p hp3 Cb TD R H0 H U T hG hHo hHle hTm hPin
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3) :=
    { R := R
      H := H
      H_open := hHo
      T := T
      T_mem := hTm
      U := fun σ => senCocycleMatrixCp p U σ
      U_int := by
        intro σ _ i j I
        exact norm_coeff_map_padicIntSeries_le_one p (U σ i j) I
      U_one := Ui_one_of_galData p hG
      U_mul := fun σ hσ τ hτ => Ui_mul_eq_mul_map_act p hp3 hG σ τ (hHle hσ) (hHle hτ)
      U_cont := by
        intro r hr ε hε
        have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by linarith) _).le.trans hr.1
        have hr1 : r < 1 := hr.2.1
        have hρ : max r (p : ℝ)⁻¹ < 1 := max_lt hr1 (inv_lt_one_of_one_lt₀ hp1)
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hρ
        filter_upwards [hG.2.2.2.1 k] with σ hσ hσH i j
        have hmem := hσ (hHle hσH) i j
        rw [Ui_sub_one_apply p U σ i j]
        exact (gaussNorm_le_max_pow_of_mem_maxIdeal_pow p hmem hr0 hr1.le).trans hk.le
      U_sen := fun σ hσ => hTs σ hσ
      n1 := max n2 n5
      n1_le := hn2.trans (le_max_left _ _)
      c := c
      T_bound := fun n hn i j => hTb n (le_of_max_le_left hn) i j
      J := fun n hn χ hχ => hJ5 n (le_of_max_le_right hn) χ hχ
      C0 := p
      dA_snorm_le := fun n hn x hx =>
        norm_invariant_deriv_le_mul p hp3 n (hn2.trans ((le_max_left _ _).trans hn)) x hx }
  exact ⟨D, ⟨rfl, hHle, fun σ _ i j => rfl, hPin⟩⟩

theorem free_module_form_of_sen_operator (hSen : ExistsSenModuleOfTilt) : senDataModuleLeaf := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R H0 U hG
  obtain ⟨D, hD⟩ := hSen p hp3 Cb TD R H0 U hG
  obtain ⟨C, C', N, hR, hL⟩ := AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.senModuleLeafTheoremCp_holds p hp3 (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3) D
  exact ⟨D, hD, C, C', N, hR, hL⟩

end

end AbsoluteGrothendieck.SenDataFromTilt.SenOperatorModule
