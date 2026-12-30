import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Compactness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.DecompositionContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.FactorizationTheorem
namespace AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem cusps_zero {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) :
    Cusps p H a (0 : Fin 1 → Fin h → ℤ_[p]) := by
  refine ⟨⟨by simp, fun t ht => ⟨0, fun c => ?_⟩⟩, fun σ _ c => by simp⟩
  rw [Subsingleton.elim c 0]
  simp only [Fin.sum_univ_one] at ht
  simp [ht]

theorem eq_zero_of_ballMass_eq_zero (hp2 : p ≠ 2) (hEV : GroupRingEvaluationRules p) {h : ℕ} (f : padicIntMvPowerSeries p h) (hc : constantCoeff f = 0)
    (hf : ∀ (m : ℕ) (y : Fin h → ZMod (p ^ m)), y ≠ 0 → levelCoeff₂ m f y = 0) : f = 0 := by
  refine (hEV h).2.1 hp2 f fun ξ hξ => ?_
  obtain ⟨m, hm⟩ := hξ
  have red : ∀ ξ' : Fin h → ℂ_[p], (∀ i, ξ' i ^ p ^ m = 1) → ev p ξ' f = padicIntToComplexPadic p (levelCoeff₂ m f 0) := by
    intro ξ' hξ'
    rw [ev_eq_sum_levelCoeff_mul_levelMonomial f hξ', Finset.sum_eq_single 0 (fun b _ hb => by rw [hf m b hb]; simp [levelMonomial] ) (by simp)]
    simp [levelMonomial]
  have e1 := red 1 (fun i => by simp)
  rw [(hEV h).1 f, hc] at e1
  rw [red ξ hm, ← e1]
  simp

theorem exists_coboundary_of_weights_zero (hp2 : p ≠ 2) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} (hA : Act p H a) (hν : IsAugmentationAddCocycle p H a ν) (hW : HasCocycleWeights p ν fun _ => 0) :
    ∃ μ : padicIntMvPowerSeries p h, constantCoeff μ = 0 ∧ ∀ σ ∈ H, ν σ = push p (a σ) μ - μ := by
  have hs : cuspWeightSum p (0 : Fin 1 → Fin h → ℤ_[p]) (fun _ _ => (0 : ℂ_[p])) = fun _ => 0 := by
    funext ξ; simp [cuspWeightSum]
  have hW' : HasCocycleWeights p ν (cuspWeightSum p (0 : Fin 1 → Fin h → ℤ_[p]) (fun _ _ => (0 : ℂ_[p]))) := by rw [hs]; exact hW
  obtain ⟨μ, hμ0, hμ⟩ := exists_levelCoeff_sub_coboundary_eq_zero hp2 (w64_EV p) (senWeightRules_holds p) (homWeightExistsUnique_holds₂ p) (groupRingSubstitutionRules_holds p) (substitutionJointContinuity_holds p) hA
    (cusps_zero H a) hν hW'
  refine ⟨μ, hμ0, fun σ hσ => sub_eq_zero.1 (eq_zero_of_ballMass_eq_zero hp2 (w64_EV p) _ ?_ fun m y hy =>
    hμ m σ hσ y ?_)⟩
  · rw [map_sub, map_sub, hν.2.1 σ hσ, (((groupRingSubstitutionRules_holds p).2 h h (a σ)).2.2.2 μ).1, hμ0]
    simp
  · rintro ⟨c, j, e⟩
    apply hy
    rw [e]
    funext i
    simp [vectorModPow]

end
end AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
