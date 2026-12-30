import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.DecompositionContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.CocyclePushforward
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem row_mul_eq_smul_of_vecMul {h : ℕ} (v : Fin h → ℤ_[p]) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (r : ℤ_[p])
    (hv : v ᵥ* A = r • v) :
    Matrix.of ![v] * A = r • Matrix.of ![v] := by
  ext i j
  rw [Fin.fin_one_eq_zero i]
  have e := congrFun hv j
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
  exact e

theorem isAugmentationAddCocycle_coboundary (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} (hA : Act p H a) (μ : padicIntMvPowerSeries p h) :
    IsAugmentationAddCocycle p H a fun σ => push p (a σ) μ - μ := by
  refine ⟨fun I => ?_, fun σ _ => by rw [map_sub, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.constantCoeff_push_of_rules hPU, sub_self],
    fun σ hσ τ hτ => ?_⟩
  · simp only [map_sub]
    exact ((hPC _ (H : Set (padicInertiaSubgroup p)) h h).1 a (fun _ => μ) hA.2.2.2
      (fun _ => continuousOn_const) I).sub continuousOn_const
  · beta_reduce
    rw [AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_sub_of_rules hPU, (hPU.2 h h (a σ)).2.2.1, ← hA.2.2.1 σ hσ τ hτ]
    abel

theorem cocycle_components_cocycle_rule (hp2 : p ≠ 2) (hEV : GroupRingEvaluationRules p) (hPU : GroupRingSubstitutionRules p) {h n : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {x : Fin n → Fin h → ℤ_[p]} (hn : 3 ≤ n)
    (hx : Cusps p H a x) (ν' : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (νc : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1)
    (hν' : IsAugmentationAddCocycle p H a ν') (hc0 : ∀ c, ∀ σ ∈ H, constantCoeff (νc c σ) = 0)
    (hdec : ∀ σ ∈ H, ν' σ = ∑ c, push p ![x c] (νc c σ)) :
    ∀ c, ∀ σ ∈ H, ∀ τ ∈ H, νc c (σ * τ) = νc c σ + push p (tw p 1 σ) (νc c τ) := by
  intro c σ hσ τ hτ
  have hsum0 : ∑ c, push p ![x c] (νc c (σ * τ) - (νc c σ + push p (tw p 1 σ) (νc c τ))) = 0 := by
    simp only [AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_sub_of_rules hPU, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_add_of_rules hPU, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [← hdec _ (H.mul_mem hσ hτ), ← hdec σ hσ]
    have e3 : ∑ c, push p ![x c] (push p (tw p 1 σ) (νc c τ)) = push p (a σ) (ν' τ) := by
      rw [hdec τ hτ, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_sum_of_rules hPU]
      exact Finset.sum_congr rfl fun c _ =>
        AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_push_tw_of_mul_eq_smul hPU ![x c] (a σ) σ (row_mul_eq_smul_of_vecMul _ _ _ (hx.2 σ hσ c)) _
    rw [e3, hν'.2.2 σ hσ τ hτ, sub_self]
  have e2 := dec_unique hp2 hEV hx.1 hn
    (fun c => νc c (σ * τ) - (νc c σ + push p (tw p 1 σ) (νc c τ)))
    (fun c => by
      rw [map_sub, map_add, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.constantCoeff_push_of_rules hPU, hc0 c _ (H.mul_mem hσ hτ), hc0 c σ hσ,
        hc0 c τ hτ]
      simp)
    (fun m b => by rw [hsum0, levelCoeff_zero hEV]; rfl)
  exact sub_eq_zero.1 (congrFun e2 c)

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
