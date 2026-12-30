import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionRingMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.VanishingOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Substitution

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem hasSubst_inversion : HasSubst (fun i : Fin h =>
    (MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (-Pi.single i 1)) - 1 : padicComplexPowerSeries p h)) :=
  AbsoluteGrothendieck.W71.Sn.hasSubst_map_th_neg_single_sub_one

theorem constantCoeff_th_neg_single_sub_one (i : Fin h) :
    constantCoeff (MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (-Pi.single i 1)) - 1 : padicComplexPowerSeries p h) = 0 := by
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.constantCoeff_binomialMonomial, map_one, sub_self]

def inversionRingHom : padicComplexPowerSeries p h →+* padicComplexPowerSeries p h := (substAlgHom (R := ℂ_[p]) (hasSubst_inversion (p := p) (h := h))).toRingHom

theorem inversionHom_apply_eq_invA (f : padicComplexPowerSeries p h) : inversionRingHom f = groupInversionSubst p f := by
  simp [inversionRingHom, groupInversionSubst, coe_substAlgHom]

theorem invA_C (c : ℂ_[p]) : groupInversionSubst p (C c : padicComplexPowerSeries p h) = C c := by
  unfold groupInversionSubst
  exact subst_C c

def integralInversionRingHom : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.galoisSubstRingHom (p := p) (d := h) (fun _ => -1) 1

theorem integralInversion_pw (i : Fin h) (c : ℤ_[p]) : integralInversionRingHom (onePlusXPadicPow p i c) = onePlusXPadicPow p i (-c) := by
  rw [integralInversionRingHom, AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.galoisSubstRingHom_apply, AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.galoisSubst_binomialPower]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    have : ((-1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) = 0 := by
      simp [Matrix.one_apply_ne (Ne.symm hj)]
    rw [this, mul_zero]
    exact AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.binomialPower_zero j
  · simp

theorem integralInversion_th (a : Fin h → ℤ_[p]) : integralInversionRingHom (th p a) = th p (-a) := by
  unfold th
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [integralInversion_pw]; rfl

theorem inversion_map_zc (f : padicIntMvPowerSeries p h) :
    groupInversionSubst p (MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) f) = MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (integralInversionRingHom f) := by
  rw [integralInversionRingHom, AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.galoisSubstRingHom_apply]
  unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst
  rw [map_subst (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries_hasSubst _ _)]
  unfold groupInversionSubst
  congr 1
  funext i
  simp only [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries, map_sub, map_one]
  congr 2
  unfold th
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, Pi.single_apply, Ne.symm hij]

theorem inversion_map_zc_th (a : Fin h → ℤ_[p]) :
    groupInversionSubst p (MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p a)) = MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (-a)) := by
  rw [inversion_map_zc, integralInversion_th]

theorem invA_invA (f : padicComplexPowerSeries p h) : groupInversionSubst p (groupInversionSubst p f) = f := by
  have e : ∀ s : Fin h, groupInversionSubst p (MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (-Pi.single s 1)) - 1) =
      (X s : padicComplexPowerSeries p h) := by
    intro s
    rw [← inversionHom_apply_eq_invA, map_sub, map_one, inversionHom_apply_eq_invA, inversion_map_zc_th, neg_neg, (BinomialCharacter.binomialCharacterProperties_holds p h).2.2.1 s]
    simp
  have e2 := subst_comp_subst_apply (hasSubst_inversion (p := p) (h := h)) (hasSubst_inversion (p := p) (h := h)) f
  unfold groupInversionSubst
  rw [e2]
  have e3 : (fun s => subst (fun i : Fin h => (MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (-Pi.single i 1)) - 1 :
      padicComplexPowerSeries p h)) ((MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (-Pi.single s 1)) - 1 : padicComplexPowerSeries p h))) =
      (X : Fin h → padicComplexPowerSeries p h) := funext e
  rw [e3, subst_self]
  rfl

theorem inversionHom_injective : Function.Injective (inversionRingHom (p := p) (h := h)) := fun f g hfg => by
  have := congrArg (groupInversionSubst p) hfg
  rwa [inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, invA_invA, invA_invA] at this

theorem invA_preserves_vanishing (k : ℕ) (f : padicComplexPowerSeries p h) (hf : AbsoluteGrothendieck.W71.Sn.mvSeriesVanishesToOrder k f) : AbsoluteGrothendieck.W71.Sn.mvSeriesVanishesToOrder k (groupInversionSubst p f) :=
  AbsoluteGrothendieck.W71.Sn.mvSeriesVanishesToOrder_subst k constantCoeff_th_neg_single_sub_one f hf

end
end AbsoluteGrothendieck.W71.Du
