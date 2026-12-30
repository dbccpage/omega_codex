import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.ActionMatrixContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.LevelDefs

noncomputable section

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem openActionSubst_X {h : ℕ} (act : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) (i : Fin h) :
    openActionSubst p act σ (X i) = (∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1 := by
  unfold openActionSubst
  rw [subst_X (sub_hs p _)]

theorem constantCoeff_translatedActionSeries {h : ℕ} (act : OpenInertiaAction p h)
    (n : ℕ) (z : Fin h → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) (σ : padicInertiaSubgroup p)
    (hσ : σ ∈ inertiaCongruenceLevelSet p act n) (i : Fin h) :
    constantCoeff (translatedActionSeries p act σ z i) = 0 := by
  classical
  have hz1 := sub_root_norm n z hz
  set E := polydiscEvalRingHom z hz1 with hEdef
  have hE : ∀ f, padicSeriesTaylorCoeff p z f 0 = E f := fun f => (polydiscEvalRingHom_apply z hz1 f).symm
  have hpw : ∀ j, E (onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) = if i = j then 1 + z i else 1 := by
    intro j
    have hd := hσ.2 i j
    have hsplit : openActionMatrixEntry p act σ i j = (if i = j then 1 else 0) +
        (openActionMatrixEntry p act σ i j - if i = j then 1 else 0) := by ring
    rw [hsplit, padicBinomialPow_add, map_mul, ← hE, ← hE, eval_binomialSeries_eq_one_of_rootOfUnity n z j (hz j) _ hd, mul_one]
    split_ifs with hij
    · subst hij
      exact eval_binomialSeries_one z i
    · rw [padicBinomialPow_zero, hE, map_one]
  unfold translatedActionSeries
  rw [map_sub, openActionSubst_X, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply]
  show padicSeriesTaylorCoeff p z _ 0 - z i = 0
  rw [hE, map_sub, map_prod, map_one]
  simp only [hpw]
  rw [Finset.prod_ite_eq, if_pos (Finset.mem_univ _)]
  ring

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
