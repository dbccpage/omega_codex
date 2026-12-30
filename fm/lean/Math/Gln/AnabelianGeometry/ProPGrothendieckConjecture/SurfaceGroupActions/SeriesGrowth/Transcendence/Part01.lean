import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open MvPolynomial Filter

theorem vanishesOfInfinitelyManyPoints_holds : VanishesOfInfinitelyManyPoints := by
  intro C E _ _ e h c f hok hinf z hz
  letI : Algebra C E := e.toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff C _).1 fun L => ?_
  let g : MvPolynomial (Fin (c.m + 1)) C := ∑ m ∈ f.support, MvPolynomial.C (L (f.coeff m)) * ∏ i, c.y i ^ m i
  have hg : ∀ x : Fin (c.m + 1) → C, eval x g = L (eval (e ∘ c.jt x 0) f) := by
    intro x
    rw [eval_eq' (e ∘ c.jt x 0) f, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : f.coeff m * ∏ i, (e ∘ c.jt x 0) i ^ m i = (∏ i, eval x (c.y i) ^ m i) • f.coeff m := by
      rw [Algebra.smul_def, mul_comm, map_prod]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [map_pow]
      rfl
    rw [this, map_smul, smul_eq_mul, mul_comm]
    simp
  rcases hok.2.2.2 g with H | H
  · rw [← hg]
    exact H z hz
  · exfalso
    refine hinf ((eventually_cofinite.1 H).subset ?_)
    rintro x ⟨h1, h2⟩ h3
    exact h3 h1 (by rw [hg, h2, map_zero])
end ProPGrothendieck.SeriesGrowthTranscendence
