import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.CoefficientContinuity
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.ConfigurationProductFibres MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isIntegralLogarithm_map_eq_flog_sub {h : ℕ} {c ν : padicIntMvPowerSeries p h} (e : IsIntegralLogarithm p c ν) :
    ν.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) = formalLogarithm p (c.map PadicInt.Coe.ringHom) -
      (p : ℚ_[p])⁻¹ • formalLogarithm p (frob p (c.map PadicInt.Coe.ringHom)) := by
  unfold IsIntegralLogarithm at e
  rw [← inv_smul_smul₀ (padic_prime_cast_ne_zero (p := p)) (ν.map PadicInt.Coe.ringHom), e, smul_sub, inv_smul_smul₀ (padic_prime_cast_ne_zero (p := p))]

theorem integralCoeffContinuousOn_integralLogarithm {h : ℕ} {T : Type} [TopologicalSpace T] {S : Set T} {c ν : T → padicIntMvPowerSeries p h}
    (h1 : ∀ t ∈ S, constantCoeff (c t) = 1) (h2 : ∀ t ∈ S, IsIntegralLogarithm p (c t) (ν t)) (hc : integralCoeffContinuousOn S c) :
    integralCoeffContinuousOn S ν := by
  apply intCoeffContinuousOn_of_ratCoeffContinuousOn_map
  set F : T → MvPowerSeries (Fin h) ℚ_[p] := fun t => (c t).map PadicInt.Coe.ringHom with hFdef
  have hF : padicCoeffContinuousOn S F := ratCoeffContinuousOn_map_of_intCoeffContinuousOn hc
  have hF1 : ∀ t ∈ S, constantCoeff (F t) = 1 := fun t ht => constantCoeff_map_padicInt_coe_eq_one (h1 t ht)
  have hfr : padicCoeffContinuousOn S (fun t => frob p (F t)) := by
    have e : (fun t => frob p (F t)) = fun t =>
        (push p ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) (c t)).map PadicInt.Coe.ringHom :=
      funext fun t => frob_push (c t)
    rw [e]
    exact ratCoeffContinuousOn_map_of_intCoeffContinuousOn fun I => (jointContinuity_subst_prod_holds T S h h).1 (fun _ => (p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p]))
      c (fun _ _ => continuousOn_const) hc I
  have hfr1 : ∀ t ∈ S, constantCoeff (frob p (F t)) = 1 := fun t ht => by
    rw [IntegralLogarithm₂.constantCoeff_frob, hF1 t ht]
  have hA := ratCoeffContinuousOn_flog hF hF1
  have hB := ratCoeffContinuousOn_flog hfr hfr1
  intro I
  refine ContinuousOn.congr (f := fun t => coeff I (formalLogarithm p (F t)) -
    (p : ℚ_[p])⁻¹ * coeff I (formalLogarithm p (frob p (F t)))) ((hA I).sub (continuousOn_const.mul (hB I))) ?_
  intro t ht
  simp only [isIntegralLogarithm_map_eq_flog_sub (h2 t ht), map_sub, coeff_smul, hFdef]

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
