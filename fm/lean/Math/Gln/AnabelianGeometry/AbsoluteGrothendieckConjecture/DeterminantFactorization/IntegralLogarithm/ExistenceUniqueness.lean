import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.SubstitutionLinearTerms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.SubgroupsAndLogarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.Integrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.LogarithmOperator.Uniqueness
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.ConfigurationProductFibres MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padic_prime_cast_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

theorem isIntegralLogarithm_unique {h : ℕ} {c ν ν' : padicIntMvPowerSeries p h} (h1 : IsIntegralLogarithm p c ν) (h2 : IsIntegralLogarithm p c ν') : ν = ν' := by
  unfold IsIntegralLogarithm at h1 h2
  rw [← h2] at h1
  have := congrArg (fun F => (p : ℚ_[p])⁻¹ • F) h1
  simp only [inv_smul_smul₀ padic_prime_cast_ne_zero] at this
  exact mvPowerSeries_map_padicInt_coe_injective this

theorem constantCoeff_map_padicInt_coe_eq_one {h : ℕ} {c : padicIntMvPowerSeries p h} (hc : constantCoeff c = 1) :
    constantCoeff (c.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) = 1 := by
  rw [constantCoeff_map, hc, map_one]

theorem isIntegralLogarithm_mul {h : ℕ} {c c' ν ν' : padicIntMvPowerSeries p h} (hc : constantCoeff c = 1)
    (hc' : constantCoeff c' = 1) (h1 : IsIntegralLogarithm p c ν) (h2 : IsIntegralLogarithm p c' ν') : IsIntegralLogarithm p (c * c') (ν + ν') := by
  unfold IsIntegralLogarithm at *
  have a := constantCoeff_map_padicInt_coe_eq_one hc
  have b := constantCoeff_map_padicInt_coe_eq_one hc'
  rw [map_mul, IntegralLogarithm₂.frobenius_series_mul, IntegralLogarithm₂.lm_main p h _ _ a b,
    IntegralLogarithm₂.lm_main p h _ _ (by rw [IntegralLogarithm₂.constantCoeff_frob, a]) (by rw [IntegralLogarithm₂.constantCoeff_frob, b]),
    map_add, smul_add, h1, h2, smul_add]
  abel

theorem grp_single_nat {h : ℕ} (i : Fin h) (k : ℕ) :
    grp p (Pi.single i (k : ℤ_[p])) = (1 + X i) ^ k := by
  classical
  rw [grp, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
    exact AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.binomialPower_natCast_eq_pow (p := p) i k
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, onePlusXPow_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem frob_push {h : ℕ} (f : padicIntMvPowerSeries p h) :
    frob p (f.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) =
      (push p ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) f).map PadicInt.Coe.ringHom := by
  have e : (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) ℤ_[p]) ^ p - 1)) =
      fun i => grp p (((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) i) - 1 := by
    funext i
    have : ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) i = Pi.single i (p : ℤ_[p]) := by
      funext k
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, grp_single_nat]
  rw [← IntegralLogarithm₂.map_subst_eq_frobenius_map, e]
  rfl

theorem integralLog_grp_nsmul {h : ℕ} (z : Fin h → ℤ_[p]) (n : ℕ) : grp p (n • z) = grp p z ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, grp_zero_eq_one]
  | succ n ih => rw [succ_nsmul, grp_add_eq_mul, ih, pow_succ]

theorem isIntegralLogarithm_grp {h : ℕ} (z : Fin h → ℤ_[p]) : IsIntegralLogarithm p (grp p z) 0 := by
  unfold IsIntegralLogarithm
  have e : push p ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) (grp p z) = grp p z ^ p := by
    rw [push_grp, Matrix.vecMul_smul, Matrix.vecMul_one, Nat.cast_smul_eq_nsmul, integralLog_grp_nsmul]
  rw [frob_push, e, map_pow, IntegralLogarithm₂.flog_pow_eq_smul p _ (constantCoeff_map_padicInt_coe_eq_one (grp_cc z)), map_zero, smul_zero,
    sub_self]

theorem exists_isIntegralLogarithm {h : ℕ} (c : padicIntMvPowerSeries p h) (hc : constantCoeff c = 1) :
    ∃ ν, IsIntegralLogarithm p c ν ∧ 2 ≤ ν.order := by
  obtain ⟨μ, hμ, e⟩ := (frobeniusLogBijective_holds p h).1 c hc
  exact ⟨μ, e, hμ⟩

theorem isIntegralLogarithm_surjective {h : ℕ} (ν : padicIntMvPowerSeries p h) (hν : 2 ≤ ν.order) :
    ∃ c, 2 ≤ (c - 1).order ∧ IsIntegralLogarithm p c ν := by
  obtain ⟨c, ⟨hc, e⟩, -⟩ := (frobeniusLogBijective_holds p h).2 ν hν
  exact ⟨c, hc, e⟩

theorem isIntegralLogarithm_injective {h : ℕ} {c c' ν : padicIntMvPowerSeries p h} (hc : constantCoeff c = 1)
    (hc' : constantCoeff c' = 1) (hl : lin p c = lin p c') (h1 : IsIntegralLogarithm p c ν) (h2 : IsIntegralLogarithm p c' ν) :
    c = c' := by
  have ho : 2 ≤ (c' - c).order := by
    rw [two_le_order_iff_constantCoeff_lin, map_sub, hc, hc', sub_self, lin_sub_eq, hl, sub_self]
    exact ⟨rfl, rfl⟩
  refine (LogarithmOperator.lo_unique p (IntegralLogarithm₂.lm_main p) c c' hc ho ?_).symm
  unfold LogarithmOperator.lo_M
  unfold IsIntegralLogarithm at h1 h2
  rw [← h1, ← h2]

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
