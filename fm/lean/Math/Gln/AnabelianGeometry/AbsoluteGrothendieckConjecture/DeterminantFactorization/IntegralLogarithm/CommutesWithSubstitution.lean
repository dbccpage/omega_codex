import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.ExistenceUniqueness
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.ConfigurationProductFibres MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem subst_flog_eq_flog_subst {j h : ℕ} {b : Fin j → MvPowerSeries (Fin h) ℚ_[p]} (hb : HasSubst b)
    (G : MvPowerSeries (Fin j) ℚ_[p]) (hG : constantCoeff G = 1) :
    subst b (formalLogarithm p G) = formalLogarithm p (subst b G) := by
  have ha : HasSubst (fun _ : Unit => G - 1) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp [hG]
  unfold formalLogarithm
  rw [PowerSeries.subst_def, PowerSeries.subst_def, subst_comp_subst_apply ha hb, subst_sub hb,
    mvPowerSeries_subst_one hb]

theorem isIntegralLogarithm_push {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) {c ν : padicIntMvPowerSeries p j}
    (hc : constantCoeff c = 1) (h1 : IsIntegralLogarithm p c ν) : IsIntegralLogarithm p (push p y c) (push p y ν) := by
  unfold IsIntegralLogarithm at *
  have hb := PzK_hasSubst (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) y
  have hfr : frob p ((push p y c).map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) =
      subst (binomialSubstitution PadicInt.Coe.ringHom y) (frob p (c.map PadicInt.Coe.ringHom)) := by
    have hm : y * ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) =
        ((p : ℤ_[p]) • (1 : Matrix (Fin j) (Fin j) ℤ_[p])) * y := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [frob_push, frob_push, ← map_push_eq_subst_binomialSubstitution, push_push_eq_push_mul, push_push_eq_push_mul, hm]
  rw [hfr, map_push_eq_subst_binomialSubstitution, map_push_eq_subst_binomialSubstitution, ← subst_flog_eq_flog_subst hb _ (constantCoeff_map_padicInt_coe_eq_one hc),
    ← subst_flog_eq_flog_subst hb _ (by rw [IntegralLogarithm₂.constantCoeff_frob, constantCoeff_map_padicInt_coe_eq_one hc]), ← coe_substAlgHom hb]
  have hlin : ∀ x : MvPowerSeries (Fin j) ℚ_[p],
      (p : ℚ_[p]) • substAlgHom hb x = substAlgHom hb ((p : ℚ_[p]) • x) := fun x =>
    (map_smul (substAlgHom hb) (p : ℚ_[p]) x).symm
  rw [hlin, hlin, ← map_sub, h1]

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
