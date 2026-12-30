import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.AdditiveCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
namespace AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem lin_sub₂ {h : ℕ} (f g : padicIntMvPowerSeries p h) : lin p (f - g) = lin p f - lin p g :=
  funext fun i => by simp [lin, map_sub]

theorem lin_one₂ {h : ℕ} : lin p (1 : padicIntMvPowerSeries p h) = 0 :=
  funext fun i => by simp [lin, coeff_one]

theorem cocycle_eq_groupLike_mul_coboundary : Cob_Cut p := by
  intro hp2 h H a u hA hu hS hfix
  have hLL := integralLogarithmRules_holds p hp2 h
  have hGR := w64_GR p h
  have hPU := groupRingSubstitutionRules_holds p
  choose! ν hνL hν2 using fun σ (hσ : σ ∈ H) => hLL.1 (u σ) (hu.2.1 σ hσ)
  obtain ⟨hνA, -, hiff⟩ := senWeightsExist_holds₃ p hp2 h H a u ν hA hu hνL
  have hW : HasCocycleWeights p ν fun _ => 0 := (hiff _).1 hS
  obtain ⟨μ, hμ0, hμ⟩ := exists_coboundary_of_weights_zero hp2 hA hνA hW
  have hlin : lin p μ = 0 := by
    refine hfix H (lin p μ) hA.1 le_rfl fun σ hσ => ?_
    have e1 : lin p (ν σ) = 0 := ((hGR.2.2.2.2.2 (ν σ)).1 (hν2 σ hσ)).2
    rw [hμ σ hσ, lin_sub₂, ((hPU.2 h h (a σ)).2.2.2 μ).2] at e1
    exact sub_eq_zero.1 e1
  have hμ2 : 2 ≤ μ.order := (hGR.2.2.2.2.2 μ).2 ⟨hμ0, hlin⟩
  obtain ⟨f, hf2, hfL⟩ := hLL.2.2.2.2.2.1 μ hμ2
  have hf' := (hGR.2.2.2.2.2 (f - 1)).1 hf2
  have hfc : constantCoeff f = 1 := by
    have e := hf'.1
    rw [map_sub, map_one, sub_eq_zero] at e
    exact e
  have hfl : lin p f = 0 := by
    have e := hf'.2
    rwa [lin_sub₂, lin_one₂, sub_zero] at e
  refine ⟨f, (MvPowerSeries.isUnit_iff_constantCoeff).2 (by rw [hfc]; exact isUnit_one), fun σ hσ => ?_⟩
  have hu1 := hu.2.1 σ hσ
  have hpf : constantCoeff (push p (a σ) f) = 1 := by rw [((hPU.2 h h (a σ)).2.2.2 f).1, hfc]
  have hg1 := (hGR.2.2.1 (lin p (u σ))).1
  refine hLL.2.2.2.2.2.2.1 _ _ (ν σ + μ) ?_ ?_ ?_ ?_ ?_
  · rw [map_mul, hu1, hfc, one_mul]
  · rw [map_mul, hg1, hpf, one_mul]
  · rw [hGR.2.2.2.2.1, hGR.2.2.2.2.1, hfl, hu1, hfc, (hGR.2.2.1 _).2, hg1, hpf,
      ((hPU.2 h h (a σ)).2.2.2 f).2, hfl]
    simp
  · exact hLL.2.2.1 _ _ _ _ hu1 hfc (hνL σ hσ) hfL
  · have e := hLL.2.2.1 _ _ _ _ hg1 hpf (hLL.2.2.2.1 (lin p (u σ))) (hLL.2.2.2.2.1 h (a σ) f μ hfc hfL)
    have e2 : ν σ + μ = 0 + push p (a σ) μ := by rw [hμ σ hσ]; ring
    rw [e2]
    exact e

end
end AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
