import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.Substitution
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lin_add_eq {h : ℕ} (f g : padicIntMvPowerSeries p h) : lin p (f + g) = lin p f + lin p g := by
  funext i
  simp [lin]

theorem lin_sub_eq {h : ℕ} (f g : padicIntMvPowerSeries p h) : lin p (f - g) = lin p f - lin p g := by
  funext i
  simp [lin]

theorem lin_sum_eq {h : ℕ} {ι : Type*} (s : Finset ι) (f : ι → padicIntMvPowerSeries p h) :
    lin p (∑ k ∈ s, f k) = ∑ k ∈ s, lin p (f k) := by
  funext i
  simp [lin, map_sum, Finset.sum_apply]

theorem lin_C_eq_zero {h : ℕ} (a : ℤ_[p]) : lin p (C a : padicIntMvPowerSeries p h) = 0 := by
  funext i
  simp [lin, coeff_C]

theorem lin_X_eq_single {h : ℕ} (i : Fin h) : lin p (X i : padicIntMvPowerSeries p h) = Pi.single i 1 := by
  funext k
  simp [lin, coeff_X, Pi.single_apply, Finsupp.single_left_inj]

theorem lin_C_mul₂ {h : ℕ} (a : ℤ_[p]) (F : padicIntMvPowerSeries p h) : lin p (C a * F) = a • lin p F := by
  rw [lin_mul_eq_constantCoeff_smul, lin_C_eq_zero]
  simp

theorem two_le_order_sub_constant_sub_linear {h : ℕ} (f : padicIntMvPowerSeries p h) :
    2 ≤ (f - C (constantCoeff f) - ∑ i, C (lin p f i) * X i).order := by
  rw [two_le_order_iff_constantCoeff_lin]
  constructor
  · simp [map_sum]
  · rw [lin_sub_eq, lin_sub_eq, lin_C_eq_zero, lin_sum_eq]
    simp only [lin_C_mul₂, lin_X_eq_single]
    funext k
    simp [Finset.sum_apply, Pi.single_apply]

theorem lin_push {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    lin p (push p y f) = lin p f ᵥ* y := by
  set g := f - C (constantCoeff f) - ∑ i, C (lin p f i) * X i with hg
  have hf : f = C (constantCoeff f) + ∑ i, C (lin p f i) * X i + g := by
    rw [hg]
    ring
  have hgo : 2 ≤ g.order := two_le_order_sub_constant_sub_linear f
  have hpg := ((two_le_order_iff_constantCoeff_lin _).1 (integralLog_push_order y g hgo)).2
  have hR : ∀ F, push p y F = substAlgHom (push_hasSubst y) F := fun F => by
    rw [coe_substAlgHom]
    rfl
  have hC : ∀ a : ℤ_[p], substAlgHom (push_hasSubst y) (C a : padicIntMvPowerSeries p j) = C a := fun a => by
    rw [c_eq_algebraMap, AlgHom.commutes, c_eq_algebraMap]
  have hX : ∀ i, substAlgHom (push_hasSubst y) (X i : padicIntMvPowerSeries p j) = grp p (y i) - 1 := fun i => by
    rw [coe_substAlgHom, subst_X (push_hasSubst y)]
  conv_lhs => rw [hf, hR, map_add, map_add, map_sum, ← hR g]
  simp only [map_mul, hC, hX]
  rw [lin_add_eq, lin_add_eq, lin_C_eq_zero, lin_sum_eq, hpg]
  simp only [lin_C_mul₂, lin_sub_eq, lin_grp, lin_one_eq_zero, sub_zero, zero_add, add_zero]
  funext l
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem substitution_rules_holds : GroupRingSubstitutionRules p :=
  ⟨fun _ f => push_one_matrix f, fun _ _ y =>
    ⟨⟨substAlgHom (push_hasSubst y), fun f => by rw [coe_substAlgHom]; rfl⟩,
      push_grp y, fun _ y' f => push_push_eq_push_mul y y' f,
      fun f => ⟨push_cc y f, lin_push y f⟩⟩⟩

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
