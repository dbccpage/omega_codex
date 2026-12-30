import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.Basic

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def mulPPullbackCp {h : ℕ} (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h := mulPPullback p ℂ_[p] f

def seriesPadicIntToCp {h : ℕ} (b : padicIntMvPowerSeries p h) : padicComplexPowerSeries p h := MvPowerSeries.map (rankOneBaseCp p).ι b

def senOperatorTwistConstant : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ)
    (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e)) (b : padicIntMvPowerSeries p (d + 1 + e)) (la : padicInertiaSubgroup p → ℤ_[p]),
    p ≠ 2 → abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0 →
    (∀ σ ∈ H0, isFrobeniusLog p (U σ) (ν σ)) →
    ContinuousOn la H0 → (∀ σ ∈ H0, ∀ τ ∈ H0, la (σ * τ) = la σ + la τ) →
    (∀ σ ∈ H0, ν σ = latticeActionSubst p act σ b - b + C (la σ)) →
    ∀ th uu, isLogHodgeTateDecomposition p d e c up th uu →
      ∃ κ : ℂ_[p], T0 - C ((p : ℂ_[p])⁻¹) * mulPPullbackCp p T0 -
        senDerivation₂ p d e c th (seriesPadicIntToCp p b) = C κ

def senOperatorFormOfConstant : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (T0 : padicComplexPowerSeries p (d + 1 + e)) (w0 : ℤ)
    (b : padicIntMvPowerSeries p (d + 1 + e)) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (uu : Fin e → padicComplexPowerSeries p (d + 1 + e)),
    p ≠ 2 → isHodgeTateDatum p d e act c up → isLogHodgeTateDecomposition p d e c up th uu → constantCoeff T0 = (w0 : ℂ_[p]) →
    (∃ κ : ℂ_[p], T0 - C ((p : ℂ_[p])⁻¹) * mulPPullbackCp p T0 -
        senDerivation₂ p d e c th (seriesPadicIntToCp p b) = C κ) →
    ∃ (u : padicComplexPowerSeries p (d + 1 + e)) (a : Fin (d + 1) → ℂ_[p]) (b' : Fin e → ℂ_[p]),
      (∀ I, ‖coeff I u‖ ≤ 1) ∧ ‖constantCoeff u‖ = 1 ∧
      T0 * u = C (w0 : ℂ_[p]) * u + senDerivation₂ p d e c th u + (∑ j, C (a j) * th j) * u +
        (∑ l, C (b' l) * uu l) * u

theorem evalCpSeries_zero_eq_constantCoeff {h : ℕ} (f : padicComplexPowerSeries p h) :
    evalCpSeries p (fun _ => (0 : ℂ_[p])) f = constantCoeff f := by
  unfold evalCpSeries
  rw [tsum_eq_single 0]
  · simp
  · intro J hJ
    obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hJ (Finsupp.ext hc)
    have : ∏ k, (0 : ℂ_[p]) ^ (J k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [this, mul_zero]

theorem constantCoeff_eq_of_abelRelationHypotheses {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {H0 H1 : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e)}
    {T0 : padicComplexPowerSeries p (d + 1 + e)} {n1 : ℕ} {c' : ℝ} {w0 : ℤ}
    (hH : abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0) : constantCoeff T0 = (w0 : ℂ_[p]) := by
  have h0 := hH.2.2.2 0 (fun _ => 0) (fun i => by simp)
  rwa [evalCpSeries_zero_eq_constantCoeff] at h0

theorem senFormOfFrobeniusLog_of_steps (hA : senOperatorTwistConstant p) (hB : senOperatorFormOfConstant p) :
    senFormOfFrobeniusLog p := by
  intro d e act c up H0 H1 U T0 n1 c' w0 ν b la hp hH hLL hla hhom hν th uu hlog
  exact hB d e act c up T0 w0 b th uu hp hH.1 hlog (constantCoeff_eq_of_abelRelationHypotheses p hH)
    (hA d e act c up H0 H1 U T0 n1 c' w0 ν b la hp hH hLL hla hhom hν th uu hlog)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
