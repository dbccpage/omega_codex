import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.BinomialPowers
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_coe_ringHom_injective : Function.Injective (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :=
  fun _ _ h => Subtype.ext h

theorem mvPowerSeries_map_padicInt_coe_injective {h : ℕ} :
    Function.Injective (MvPowerSeries.map (σ := Fin h) (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) :=
  mvPowerSeries_map_injective padicInt_coe_ringHom_injective

theorem onePlusXPow_add {h : ℕ} (i : Fin h) (a b : ℤ_[p]) :
    onePlusXPadicPow p i (a + b) = onePlusXPadicPow p i a * onePlusXPadicPow p i b := by
  apply mvPowerSeries_map_padicInt_coe_injective
  rw [map_mul, map_padicBinomialPow_eq_subst, map_padicBinomialPow_eq_subst, map_padicBinomialPow_eq_subst]
  exact binomialPowerOver_add _ i a b

theorem onePlusXPow_zero {h : ℕ} (i : Fin h) : onePlusXPadicPow p i 0 = 1 := by
  apply mvPowerSeries_map_padicInt_coe_injective
  rw [map_padicBinomialPow_eq_subst, padicBinomialSeries_zero_eq_one, mvPowerSeries_subst_one (hasSubst_const_X i), map_one]

theorem coeff_onePlusXPow_eq_choose {h : ℕ} (j : Fin h) (a : ℤ_[p]) (e : Fin h →₀ ℕ) :
    coeff e (onePlusXPadicPow p j a) = if e = Finsupp.single j (e j) then Ring.choose a (e j) else 0 := by
  rw [onePlusXPadicPow, AbsoluteGrothendieck.MultivariableSenOperator.Leaf.coeff_substX]
  split_ifs <;> simp [coeff_padicBinomialSeries]

theorem lin_onePlusXPow_eq_single {h : ℕ} (j : Fin h) (a : ℤ_[p]) : lin p (onePlusXPadicPow p j a) = Pi.single j a := by
  funext i
  simp only [lin, coeff_onePlusXPow_eq_choose]
  by_cases hij : i = j
  · subst hij; simp [Ring.choose_one_right]
  · rw [if_neg, Pi.single_eq_of_ne hij]
    intro hc
    have := congrArg (fun e => e i) hc
    simp [Finsupp.single_apply, hij, Ne.symm hij] at this

theorem lin_mul_eq_constantCoeff_smul {h : ℕ} (f g : padicIntMvPowerSeries p h) :
    lin p (f * g) = constantCoeff f • lin p g + constantCoeff g • lin p f := by
  funext i
  simp only [lin, coeff_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [coeff_zero_eq_constantCoeff_apply]
  ring

theorem lin_one_eq_zero {h : ℕ} : lin p (1 : padicIntMvPowerSeries p h) = 0 := by
  funext i
  simp [lin, coeff_one]

theorem constantCoeff_prod_and_lin_prod {h : ℕ} {ι : Type*} (s : Finset ι) (f : ι → padicIntMvPowerSeries p h)
    (hf : ∀ k ∈ s, constantCoeff (f k) = 1) :
    constantCoeff (∏ k ∈ s, f k) = 1 ∧ lin p (∏ k ∈ s, f k) = ∑ k ∈ s, lin p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin_one_eq_zero]
  | insert b s hb ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have hb1 := hf b (Finset.mem_insert_self b s)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, map_mul, h1, hb1, lin_mul_eq_constantCoeff_smul, hb1, h1, h2]
    simp [add_comm]

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
