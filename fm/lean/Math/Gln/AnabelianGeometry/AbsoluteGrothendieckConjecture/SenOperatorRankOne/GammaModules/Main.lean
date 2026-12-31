import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.MaximalIdealPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Main

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance MvPowerSeries Filter Topology

noncomputable section

theorem norm_coeff_map_padicIntSeries_le_one (p : ℕ) [Fact p.Prime] (f : padicIntSeries p) (I : Fin 1 →₀ ℕ) :
    ‖coeff I (MvPowerSeries.map (rankOneBaseCp p).ι f)‖ ≤ 1 := by
  rw [coeff_map]
  exact norm_iota_padicInt_le_one₂ _ _

theorem cocycleBaseChangeCp_sub_one (p : ℕ) [Fact p.Prime] {R : ℕ}
    (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p]) (i j : Fin R) :
    cocycleBaseChangeCp p U a i j - (1 : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) i j =
      MvPowerSeries.map (rankOneBaseCp p).ι (U a i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j) := by
  show (MvPowerSeries.map (rankOneBaseCp p).ι (U a i j) : MvPowerSeries (Fin 1) ℂ_[p]) -
      (1 : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) ℂ_[p])) i j = _
  rw [map_sub]
  congr 1
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

theorem senModuleOfCocycle_of_deriv_of_normalForm (h2 : cocycleDerivExists) (h4 : cocycleDerivCommutes) (h5 : torsionNormalFormExists) :
    senModuleOfCocycle := by
  intro p _ hp3 R m0 U hG
  obtain ⟨T, hTm, hTs, c, n2, hTb⟩ := h2 p hp3 R m0 U hG
  obtain ⟨n5, -, hJ⟩ := h5 p hp3 R m0 U hG T hTm hTs
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3) :=
    { R := R
      H := chiCongruenceSubgroup p m0
      H_open := gam_open p m0
      T := T
      T_mem := hTm
      U := fun σ => cocycleBaseChangeCp p U (cyclotomicCharPadicInt p σ)
      U_int := by
        intro σ _ i j I
        exact norm_coeff_map_padicIntSeries_le_one p (U (cyclotomicCharPadicInt p σ) i j) I
      U_one := by
        show cocycleBaseChangeCp p U (cyclotomicCharPadicInt p 1) = 1
        have h1 : cyclotomicCharPadicInt p 1 = 1 := by simp [cyclotomicCharPadicInt]
        rw [h1, cocycleBaseChangeCp, hG.2.1]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      U_mul := fun σ hσ τ hτ => cocycleBaseChangeCp_mul p hp3 hG σ τ hσ hτ
      U_cont := by
        intro r hr ε hε
        have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by linarith) _).le.trans hr.1
        have hr1 : r < 1 := hr.2.1
        have hρ : max r (p : ℝ)⁻¹ < 1 := max_lt hr1 (inv_lt_one_of_one_lt₀ hp1)
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hρ
        obtain ⟨N, hN⟩ := hG.2.2.2.1 k
        have hopen := gam_open p N
        have h1 : (1 : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ∈ {σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p | isOneModPow p N (cyclotomicCharPadicInt p σ)} := by
          simp [isOneModPow, cyclotomicCharPadicInt]
        filter_upwards [hopen.mem_nhds h1] with σ hσN hσH i j
        have hmem := hN (cyclotomicCharPadicInt p σ) hσH hσN i j
        rw [cocycleBaseChangeCp_sub_one p U _ i j]
        exact (gaussNorm_le_max_pow_of_mem_maxIdeal_pow p hmem hr0 hr1.le).trans hk.le
      U_sen := fun σ hσ => h4 p hp3 R m0 U hG T hTm hTs σ hσ
      n1 := max n2 n5
      n1_le := Nat.zero_le _
      c := c
      T_bound := fun n hn i j => hTb n (le_of_max_le_left hn) i j
      J := fun n hn χ hχ => hJ n (le_of_max_le_right hn) χ hχ
      C0 := p
      dA_snorm_le := fun n _ x hx => norm_invariant_deriv_le_mul p hp3 n (Nat.zero_le n) x hx }
  exact ⟨D, rfl, fun σ hσ => hσ, fun σ _ i j => rfl, hTs⟩

theorem multFormalGroupData_of (hS : senModuleOfCocycle) : hodgeTateGammaModuleLeaf := by
  intro p _ hp3 R m0 U hG
  obtain ⟨D, hD⟩ := hS p hp3 R m0 U hG
  obtain ⟨C, C', N, hR, hL⟩ := AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.senModuleLeafTheoremCp_holds p hp3 (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3) D
  exact ⟨D, hD, C, C', N, hR, hL⟩

theorem kummer_sen_module_exists_of (hL : hodgeTateGammaModuleLeaf) (hI : kummerModuleProperties) : kummerSenModuleExists := by
  intro p _ hp3 k hk
  obtain ⟨hG, hI2⟩ := hI p hp3 k hk
  obtain ⟨D, hD, C, C', N, hR, hLc⟩ := hL p hp3 1 k (kummerCocycle p k) hG
  exact ⟨D, C, C', N, hD, hR, hLc, (hI2 D hD C C' N hR).1, (hI2 D hD C C' N hR).2⟩

end

end AbsoluteGrothendieck.SenOperatorRankOne.A
