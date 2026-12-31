import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.ProductCoefficientContinuity
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_push_eq_sum {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p j) (I : Fin h →₀ ℕ) :
    coeff I (push p y f) = ∑ d ∈ (Finsupp.finite_of_degree_lt (σ := Fin j) (Finsupp.degree I + 1)).toFinset,
      coeff d f * coeff I (∏ k, (grp p (y k) - 1) ^ d k) := by
  classical
  set N := Finsupp.degree I + 1 with hN
  set s := (Finsupp.finite_of_degree_lt (σ := Fin j) N).toFinset with hs
  set P : padicIntMvPowerSeries p j := ∑ d ∈ s, C (coeff d f) * monomial d 1 with hPdef
  have hmem : ∀ d, d ∈ s ↔ Finsupp.degree d < N := fun d => by simp [s]
  have hP : ∀ d, Finsupp.degree d < N → coeff d P = coeff d f := by
    intro d hd
    simp only [P, map_sum, coeff_C_mul, coeff_monomial]
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hd'
      exact absurd ((hmem d).2 hd) hd'
  have hord : (N : ℕ∞) ≤ (f - P).order := nat_le_order fun d hd => by rw [map_sub, hP d hd, sub_self]
  have h0 : coeff I (push p y (f - P)) = 0 := by
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (hord.trans (push_order_le y _))
    rw [hN]
    exact_mod_cast Nat.lt_succ_self _
  set R := substAlgHom (R := ℤ_[p]) (push_hasSubst y) with hRdef
  have hR : ∀ F, push p y F = R F := fun F => by
    rw [hRdef, coe_substAlgHom]
    rfl
  have hRP : R P = ∑ d ∈ s, C (coeff d f) * ∏ k, (grp p (y k) - 1) ^ d k := by
    simp only [P, map_sum, map_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hR, ← hR, push_C, ← mvPowerSeries_prod_X_pow_eq_monomial, hR, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow, ← hR, push_X_eq_grp_sub_one]
  have e : push p y f = R P + push p y (f - P) := by
    rw [hR, hR, map_sub]
    ring
  rw [e, map_add, h0, add_zero, hRP, map_sum]
  simp only [coeff_C_mul]

theorem jointContinuity_subst_prod_holds : SubstitutionJointContinuity p := by
  intro T _ S j h
  refine ⟨fun y f hy hf I => ?_, fun f g hf hg I => integralCoeffContinuousOn_mul hf hg I⟩
  simp only [coeff_push_eq_sum]
  refine continuousOn_finsetSum _ fun d _ => (hf d).mul ?_
  refine CC_prod (S := S) _ (fun k _ => CC_pow (CC_sub (CC_grp fun b => hy k b)
    (CC_const 1)) _) I

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
