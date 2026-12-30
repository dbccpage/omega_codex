import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.VectorNorms

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  MvPowerSeries Filter Topology

noncomputable section

theorem eq_zero_of_mulInvariantDerivation_eq_zero {p : ℕ} [Fact p.Prime] (g : MvPowerSeries (Fin 1) ℂ_[p])
    (hg : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation g = 0) (h0 : constantCoeff g = 0) : g = 0 := by
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation_apply] at hg
  have h1 : (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hd : pderiv (R := ℂ_[p]) 0 g = 0 := (mul_eq_zero.mp hg).resolve_left h1
  ext I
  rw [map_zero]
  rcases Nat.eq_zero_or_pos (I 0) with hI | hI
  · have : I = 0 := Finsupp.ext fun i => by
      fin_cases i
      simpa using hI
    subst this
    rw [coeff_zero_eq_constantCoeff_apply, h0]
  · obtain ⟨k, hk⟩ : ∃ k, I 0 = k + 1 := ⟨I 0 - 1, by omega⟩
    have hI' : I = Finsupp.single 0 k + Finsupp.single 0 1 := Finsupp.ext fun i => by
      fin_cases i
      simp [hk]
    have h2 : coeff (Finsupp.single (0 : Fin 1) k) (pderiv (R := ℂ_[p]) 0 g) = 0 := by
      rw [hd]; exact map_zero _
    rw [coeff_pderiv, ← hI', Finsupp.single_eq_same] at h2
    have hk0 : ((k : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact (mul_eq_zero.mp h2).resolve_right hk0

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)

theorem eq_zero_of_ds_eq_zero (g : (rankOneBaseCp p).PS) (hg : (multFormalGroupFunctions p hp3).ds g = 0)
    (h0 : constantCoeff g = 0) : g = 0 :=
  eq_zero_of_mulInvariantDerivation_eq_zero (p := p) g hg h0

theorem cm_act_one (σ : padicInertiaSubgroup p) : (multFormalGroupFunctions p hp3).act σ 1 = 1 := by
  rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply (multFormalGroupFunctions p hp3), map_one]

theorem cm_chi_inv (σ : padicInertiaSubgroup p) :
    (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * (rankOneBaseCp p).ι ((((rankOneBaseCp p).chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
  rw [← map_mul]
  have : inertiaCyclotomicCharVal p σ * ((((rankOneBaseCp p).chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    show (((rankOneBaseCp p).chi σ : ℤ_[p]ˣ) : ℤ_[p]) * _ = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [this, map_one]

theorem ds_act_eq_chi_mul (σ : padicInertiaSubgroup p) (f : (rankOneBaseCp p).PS) :
    (multFormalGroupFunctions p hp3).ds ((multFormalGroupFunctions p hp3).act σ f) =
      C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * (multFormalGroupFunctions p hp3).act σ ((multFormalGroupFunctions p hp3).ds f) := by
  rw [(multFormalGroupFunctions p hp3).leafDeriv_equivariant σ f, ← mul_assoc, ← map_mul, cm_chi_inv, map_one, one_mul]

theorem act_sF_eq_chi_mul (σ : padicInertiaSubgroup p) :
    (multFormalGroupFunctions p hp3).act σ (multFormalGroupFunctions p hp3).sF =
      C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * (multFormalGroupFunctions p hp3).sF := by
  set Y := multFormalGroupFunctions p hp3
  have hds : Y.ds (Y.act σ Y.sF) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) := by
    rw [ds_act_eq_chi_mul, Y.leafDeriv_leafCoord, cm_act_one, mul_one]
  have hd2 : Y.ds (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * Y.sF) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) := by
    rw [← smul_eq_C_mul, Y.ds.map_smul, Y.leafDeriv_leafCoord, smul_eq_C_mul, mul_one]
  have hc : constantCoeff (Y.act σ Y.sF) = 0 := by
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.constantCoeff_act, Y.leafCoord_constantCoeff, smul_zero]
  refine sub_eq_zero.mp (eq_zero_of_ds_eq_zero hp3 _ ?_ ?_)
  · rw [map_sub, hds, hd2, sub_self]
  · rw [map_sub, hc, map_mul, Y.leafCoord_constantCoeff, mul_zero, sub_self]

theorem cm_act_D (σ : padicInertiaSubgroup p) (f : (rankOneBaseCp p).PS) :
    (multFormalGroupFunctions p hp3).act σ ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) =
      (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds ((multFormalGroupFunctions p hp3).act σ f) := by
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_mul, act_sF_eq_chi_mul, ds_act_eq_chi_mul]
  ring

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
