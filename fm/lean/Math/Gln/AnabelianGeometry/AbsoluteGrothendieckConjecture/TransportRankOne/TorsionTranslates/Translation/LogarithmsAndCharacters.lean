import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.RingOperations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.TorsionPointVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.LogBinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_invariantDerivation {h : ℕ} (m : Fin h) (G : padicComplexPowerSeries p h) (K : Fin h →₀ ℕ) :
    coeff K (invariantDerivationPadicComplex p m G) =
      coeff (K + Finsupp.single m 1) G * ((K m : ℂ_[p]) + 1) + (K m : ℂ_[p]) * coeff K G := by
  classical
  unfold invariantDerivationPadicComplex powerSeriesPartialDeriv
  rw [add_mul, one_mul, map_add, coeff_pderiv, X_def, coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul, coeff_pderiv]
    have e : K - Finsupp.single m 1 + Finsupp.single m 1 = K := tsub_add_cancel_of_le hle
    rw [e]
    have hKm : 1 ≤ K m := by simpa using Finsupp.le_def.1 hle m
    have e2 : (((K - Finsupp.single m 1 : Fin h →₀ ℕ) m : ℕ) : ℂ_[p]) + 1 = K m := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hKm]
      ring
    rw [e2]
    ring
  · have hK : K m = 0 := by
      by_contra hne
      apply hle
      refine Finsupp.le_def.2 fun j => ?_
      by_cases hj : j = m
      · subst hj
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hj]
        exact Nat.zero_le _
    simp [hK]

theorem eq_zero_of_invariantDerivation_eq_C_mul {h : ℕ} (α : Fin h → ℂ_[p]) {G : padicComplexPowerSeries p h}
    (hG : ∀ m, invariantDerivationPadicComplex p m G = C (α m) * G) (h0 : constantCoeff G = 0) : G = 0 := by
  classical
  have step : ∀ m (K : Fin h →₀ ℕ), coeff K G = 0 → coeff (K + Finsupp.single m 1) G = 0 := by
    intro m K hK
    have e := coeff_invariantDerivation m G K
    rw [hG m, coeff_C_mul, hK] at e
    simp only [mul_zero, add_zero] at e
    have hne : ((K m : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (K m)
    exact (mul_eq_zero.1 e.symm).resolve_right hne
  have all : ∀ n (K : Fin h →₀ ℕ), K.degree = n → coeff K G = 0 := by
    intro n
    induction n with
    | zero =>
      intro K hK
      rw [(Finsupp.degree_eq_zero_iff K).1 hK, coeff_zero_eq_constantCoeff_apply, h0]
    | succ n ih =>
      intro K hK
      obtain ⟨m, hm⟩ : ∃ m, K m ≠ 0 := by
        by_contra hc
        push Not at hc
        have : K = 0 := Finsupp.ext hc
        rw [this] at hK
        simp at hK
      have hle : Finsupp.single m 1 ≤ K := by
        refine Finsupp.le_def.2 fun j => ?_
        by_cases hj : j = m
        · subst hj
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hj]
          exact Nat.zero_le _
      have e : K = (K - Finsupp.single m 1) + Finsupp.single m 1 := (tsub_add_cancel_of_le hle).symm
      rw [e]
      refine step m _ (ih _ ?_)
      have := congrArg Finsupp.degree e
      rw [map_add, Finsupp.degree_single] at this
      omega
  ext K
  rw [all _ K rfl, map_zero]

theorem invariantDerivation_sub_C_mul {h : ℕ} (m : Fin h) (F H : padicComplexPowerSeries p h) (c : ℂ_[p]) :
    invariantDerivationPadicComplex p m (F - C c * H) = invariantDerivationPadicComplex p m F - C c * invariantDerivationPadicComplex p m H := by
  unfold invariantDerivationPadicComplex powerSeriesPartialDeriv
  rw [map_sub, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  ring

theorem invariantDerivation_C {h : ℕ} (m : Fin h) (c : ℂ_[p]) : invariantDerivationPadicComplex p m (C c : padicComplexPowerSeries p h) = 0 := by
  unfold invariantDerivationPadicComplex powerSeriesPartialDeriv
  rw [pderiv_C, mul_zero]

theorem invariantDerivation_sub {h : ℕ} (m : Fin h) (F H : padicComplexPowerSeries p h) :
    invariantDerivationPadicComplex p m (F - H) = invariantDerivationPadicComplex p m F - invariantDerivationPadicComplex p m H := by
  unfold invariantDerivationPadicComplex powerSeriesPartialDeriv
  rw [map_sub, mul_sub]

theorem Hd_C {h : ℕ} (c : ℂ_[p]) : ConvergesOnOpenPolydisc₂ p (C c : padicComplexPowerSeries p h) := fun _ _ => isRestricted_C _ _

theorem eq_C_of_invariantDerivation_eq_zero {h : ℕ} {D : padicComplexPowerSeries p h} (hD : ∀ m, invariantDerivationPadicComplex p m D = 0) :
    D = C (constantCoeff D) := by
  have hG := eq_zero_of_invariantDerivation_eq_C_mul (fun _ => (0 : ℂ_[p])) (G := D - C (constantCoeff D)) (fun m => by
    rw [invariantDerivation_sub, hD m, invariantDerivation_C, sub_zero, map_zero, zero_mul]) (by simp)
  exact sub_eq_zero.1 hG

theorem torsionShift_log {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (i : Fin h) :
    shift p ζ (logOneAddX₂ p i) = logOneAddX₂ p i := by
  have hvt : ∀ m, invariantDerivationPadicComplex p m (shift p ζ (logOneAddX₂ p i) - logOneAddX₂ p i) = 0 := by
    intro m
    have hL : invariantDerivationPadicComplex p m (logOneAddX₂ p i) = C (if m = i then 1 else 0) := by
      split_ifs with hmi
      · subst hmi
        rw [map_one]
        exact AbsoluteGrothendieck.SenOperatorDepthTwo.Core.invariantDerivation_logOneAddX_self p m
      · rw [map_zero]
        exact AbsoluteGrothendieck.SenOperatorDepthTwo.Core.invariantDerivation_logOneAddX_of_ne p hmi
    have e := invariantDerivation_sub_C_mul m (shift p ζ (logOneAddX₂ p i)) (logOneAddX₂ p i) 1
    rw [map_one, one_mul, one_mul] at e
    rw [e, ← shift_invariantDerivation hζ m (Hd_log₂ i), hL, torsionShift_C, sub_self]
  have hev : evZ p ζ (logOneAddX₂ p i) = 0 := by
    obtain ⟨n, hn⟩ := hζ
    show AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalCpPowerSeries p (fun i => ζ i - 1) (AbsoluteGrothendieck.SenOperatorDepthTwo.Core.logOneAddXPadicComplex p i) = 0
    rw [AbsoluteGrothendieck.SenOperatorDepthTwo.Core.evalCpPowerSeries_logOneAddX p i _ (norm_torsionPoint_sub_one_lt_one ⟨n, hn⟩ i)]
    exact AbsoluteGrothendieck.SenOperatorDepthTwo.Core.log_tors p n (by simpa using hn i)
  have hl0 : constantCoeff (logOneAddX₂ p i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    show logOneAddX₂ p i 0 = 0
    simp [logOneAddX₂]
  have := eq_C_of_invariantDerivation_eq_zero hvt
  rw [map_sub, constantCoeff_shift₂, hev, hl0, sub_zero, map_zero] at this
  exact sub_eq_zero.1 this

theorem map_baseEmbedding_pderiv {h : ℕ} (m : Fin h) (f : padicIntMvPowerSeries p h) :
    MvPowerSeries.map (rankOneBaseCp p).ι (pderiv (R := ℤ_[p]) m f) =
      pderiv (R := ℂ_[p]) m (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  ext K
  simp [coeff_map, coeff_pderiv]

theorem invariantDerivation_iA_th {h : ℕ} (a : Fin h → ℤ_[p]) (m : Fin h) :
    invariantDerivationPadicComplex p m (iA p (th p a)) = C ((rankOneBaseCp p).ι (a m)) * iA p (th p a) := by
  have := congrArg (MvPowerSeries.map (rankOneBaseCp p).ι) (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.log_dprod (p := p) a m)
  unfold th
  unfold invariantDerivationPadicComplex powerSeriesPartialDeriv iA
  rw [map_mul, map_mul, map_add, map_one, map_X, map_C, map_baseEmbedding_pderiv] at this
  exact this

theorem torsionShift_iA_th {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (a : Fin h → ℤ_[p]) :
    shift p ζ (iA p (th p a)) = C (evZ p ζ (iA p (th p a))) * iA p (th p a) := by
  have hH0 : constantCoeff (iA p (th p a)) = 1 := by
    unfold iA th
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.constantCoeff_prod_padicBinomialPow p a, map_one]
  have hG := eq_zero_of_invariantDerivation_eq_C_mul (fun m => (rankOneBaseCp p).ι (a m))
    (G := shift p ζ (iA p (th p a)) - C (evZ p ζ (iA p (th p a))) * iA p (th p a)) (fun m => by
      rw [invariantDerivation_sub_C_mul, ← shift_invariantDerivation hζ m (Hd_iA _), invariantDerivation_iA_th,
        torsionShift_mul hζ (Hd_C _) (Hd_iA _), torsionShift_C]
      ring) (by rw [map_sub, map_mul, constantCoeff_C, hH0, constantCoeff_shift₂]; ring)
  exact sub_eq_zero.1 hG

end
end AbsoluteGrothendieck.TransportRankOne.Res
