import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Substitution

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top
  MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_subst_of_constantCoeff_zero₄ {σ τ K : Type*} [CommRing K] {a : σ → MvPowerSeries τ K} (ha : HasSubst a)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst a F) = constantCoeff F := by
  have e : F = (F - C (constantCoeff F)) + C (constantCoeff F) := by ring
  have h0 : constantCoeff (F - C (constantCoeff F)) = 0 := by
    rw [map_sub, constantCoeff_C, sub_self]
  conv_lhs => rw [e]
  rw [subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha ha0 h0, constantCoeff_C,
    zero_add]

theorem constantCoeff_inertia_subst {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    constantCoeff (openActionSubst p act σ f) = constantCoeff f :=
  constantCoeff_subst_of_constantCoeff_zero₄ (OpenGroupFoxCalculus.T_hasSubst (openActionMatrixEntry p act σ))
    (fun r => by rw [OpenGroupFoxCalculus.binomialSubstSeries, map_sub, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, map_one, sub_self]) f

theorem cc_actA {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) :
    constantCoeff (semilinearSeriesAction₂ p act σ f) = σ • constantCoeff f := by
  rw [O.action_eq_powerSeriesActionRingHom, O.powerSeriesActionRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom, constantCoeff_subst_of_constantCoeff_zero₄ (O.variableActionSeries_hasSubst act σ) (O.variableActionSeries_const act σ),
    constantCoeff_map]
  rfl

theorem constantCoeff_log_eq_zero {h : ℕ} (i : Fin h) : constantCoeff (logOneAddX₂ p i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact if_neg (by simp)

theorem constantCoeff_operator_eq_zero_of_logIdentity {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    (hHT : openActionHodgeTateData p d e act c up) {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (f : padicComplexPowerSeries p (d + 1 + e)) : constantCoeff (senDerivation₂ p d e c t f) = 0 := by
  have ht : ∀ j, constantCoeff (t j) = 0 := fun j => by
    rw [O.th_eq_logCoordinate_castAdd₂ hHT hL j, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.invMatrixLogCoordinate, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, constantCoeff_log_eq_zero, mul_zero]
  rw [senDerivation₂, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, map_mul, map_sum]
  simp [ht]

theorem pow_dvd_constantCoeff_of_mem_ideal_pow {h k : ℕ} {x : padicIntMvPowerSeries p h} (hx : x ∈ padicSeriesMaximalIdeal p h ^ k) :
    (p : ℤ_[p]) ^ k ∣ constantCoeff x := by
  have hm : Ideal.map (constantCoeff : padicIntMvPowerSeries p h →+* ℤ_[p]) (padicSeriesMaximalIdeal p h) ≤ Ideal.span {(p : ℤ_[p])} := by
    rw [padicSeriesMaximalIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | ⟨i, rfl⟩
    · rw [constantCoeff_C]
      exact Ideal.subset_span rfl
    · rw [constantCoeff_X]
      exact Ideal.zero_mem _
  have h1 := Ideal.mem_map_of_mem (constantCoeff : padicIntMvPowerSeries p h →+* ℤ_[p]) hx
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono hm k h1
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2

theorem isContinuousPadicRep_constantCoeff {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (hU : IsContinuousMatrixCocycle p act U) (H : Subgroup (padicInertiaSubgroup p)) (hH : H ≤ act.G) :
    isContinuousPadicRep p H (fun σ => (U σ).map constantCoeff) := by
  refine ⟨fun σ hσ τ hτ => ?_, fun k => (hU.2.2 k).mono fun σ hσ h1 i j => ?_⟩
  · show (U (σ * τ)).map constantCoeff = (U σ).map constantCoeff * (U τ).map constantCoeff
    rw [hU.2.1 σ (hH hσ) τ (hH hτ), Matrix.map_mul]
    congr 1
    exact Matrix.ext fun i j => constantCoeff_inertia_subst act σ _
  · have := pow_dvd_constantCoeff_of_mem_ideal_pow (hσ (hH h1) i j)
    rw [map_sub] at this
    convert this using 2
    · rfl
    · rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
