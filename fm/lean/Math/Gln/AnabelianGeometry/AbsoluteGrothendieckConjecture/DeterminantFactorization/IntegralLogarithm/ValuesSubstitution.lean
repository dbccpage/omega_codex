import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.PolydiscValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
  Matrix Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem push_C {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (a : ℤ_[p]) :
    push p y (C a : padicIntMvPowerSeries p j) = C a := by
  have : push p y (C a : padicIntMvPowerSeries p j) = substAlgHom (push_hasSubst y) (C a : padicIntMvPowerSeries p j) := by
    rw [coe_substAlgHom]
    rfl
  rw [this, c_eq_algebraMap, AlgHom.commutes, c_eq_algebraMap]

theorem push_X_eq_grp_sub_one {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (i : Fin j) :
    push p y (X i : padicIntMvPowerSeries p j) = grp p (y i) - 1 :=
  subst_X (push_hasSubst y) i

theorem push_order_le {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (g : padicIntMvPowerSeries p j) :
    g.order ≤ (push p y g).order := by
  have h1 : (1 : ℕ∞) ≤ ⨅ i, (grp p (y i) - 1).order := le_iInf fun i =>
    one_le_order_of_constantCoeff_eq_zero _ (by rw [map_sub, grp_cc, map_one, sub_self])
  calc g.order = 1 * g.order := (one_mul _).symm
    _ ≤ (⨅ i, (grp p (y i) - 1).order) * g.order := mul_le_mul' h1 le_rfl
    _ ≤ _ := le_order_subst (push_hasSubst y) g

theorem taylor_X_zero {h : ℕ} (w : Fin h → ℂ_[p]) (hw : ∀ i, ‖w i‖ < 1) (i : Fin h) :
    padicSeriesTaylorCoeff p w (X i) 0 = w i := by
  have := eval_binomialSeries_one w i
  rw [onePlusXPow_one, ← polydiscEvalRingHom_apply w hw, map_add, map_one] at this
  rw [← polydiscEvalRingHom_apply w hw]
  exact add_left_cancel this

theorem taylor_push_zero {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (z : Fin h → ℂ_[p])
    (hz : ∀ i, ‖z i‖ < 1) (f : padicIntMvPowerSeries p j) :
    padicSeriesTaylorCoeff p z (push p y f) 0 = padicSeriesTaylorCoeff p (fun i => padicSeriesTaylorCoeff p z (grp p (y i) - 1) 0) f 0 := by
  set w : Fin j → ℂ_[p] := fun i => padicSeriesTaylorCoeff p z (grp p (y i) - 1) 0 with hwdef
  have hw : ∀ i, ‖w i‖ < 1 := fun i =>
    tay_lt_one z hz _ (by rw [map_sub, grp_cc, map_one, sub_self])
  let E1 : padicIntMvPowerSeries p j →+* ℂ_[p] := (polydiscEvalRingHom z hz).comp (substAlgHom (push_hasSubst y)).toRingHom
  have hE1 : ∀ F, E1 F = padicSeriesTaylorCoeff p z (push p y F) 0 := fun F => by
    show polydiscEvalRingHom z hz (substAlgHom (push_hasSubst y) F) = _
    rw [coe_substAlgHom, polydiscEvalRingHom_apply]
    rfl
  have key := series_ringHom_ext_of_small_on_high_order E1 (polydiscEvalRingHom w hw)
    (fun a => by rw [hE1, polydiscEvalRingHom_apply, push_C, eval_C_eq_rankOneBaseCp_iota, eval_C_eq_rankOneBaseCp_iota])
    (fun i => by rw [hE1, polydiscEvalRingHom_apply, push_X_eq_grp_sub_one, taylor_X_zero w hw])
    (fun ε hε => by
      obtain ⟨N, hN⟩ := tay_small z hz ε hε
      exact ⟨N, fun g hg => by rw [hE1]; exact hN _ (hg.trans (push_order_le y g))⟩)
    (fun ε hε => by
      obtain ⟨N, hN⟩ := tay_small w hw ε hε
      exact ⟨N, fun g hg => by rw [polydiscEvalRingHom_apply]; exact hN g hg⟩) f
  rw [hE1, polydiscEvalRingHom_apply] at key
  exact key

theorem smul_ev_eq_ev_smul {h : ℕ} (σ : padicInertiaSubgroup p) (ξ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) :
    σ • ev p ξ f = ev p (fun i => σ • ξ i) f := by
  simp only [ev, AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalPadicIntSeries]
  rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.congruenceLevelSet_smul_tsum]
  congr 1
  funext M
  show galoisExtendCompletion (σ : padicAbsGaloisGroup p) _ = _
  rw [map_mul, map_prod]
  congr 1
  · exact AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe σ _
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_sub, map_one]
    rfl

theorem tay_contOn {h : ℕ} {T : Type} [TopologicalSpace T] (S : Set T) (z : Fin h → ℂ_[p])
    (hz : ∀ i, ‖z i‖ < 1) (f : T → padicIntMvPowerSeries p h) (hf : ∀ I, ContinuousOn (fun t => coeff I (f t)) S) :
    ContinuousOn (fun t => padicSeriesTaylorCoeff p z (f t) 0) S := by
  classical
  obtain ⟨r, hr0, hr1, hzr⟩ := tay_rad z hz
  intro t0 ht0
  show Tendsto _ (𝓝[S] t0) _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) hr1
  have hev : ∀ᶠ t in 𝓝[S] t0, ∀ J ∈ multiIndicesDegreeLe h N, ‖coeff J (f t) - coeff J (f t0)‖ < ε / 2 := by
    refine (Filter.eventually_all_finset _).2 fun J _ => ?_
    have h1 := (hf J t0 ht0).tendsto.sub (tendsto_const_nhds (x := coeff J (f t0)))
    rw [sub_self] at h1
    exact h1.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact half_pos hε))
  filter_upwards [hev] with t ht
  rw [dist_eq_norm]
  exact tay_close hz hr0 hr1 hzr hN hε (f t) (f t0) ht

theorem ev_one_eq_constantCoeff {h : ℕ} (f : padicIntMvPowerSeries p h) : ev p 1 f = padicIntToComplexPadic p (constantCoeff f) := by
  simp only [ev, AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalPadicIntSeries, Pi.one_apply, sub_self]
  rw [tsum_eq_single 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro M hM
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hM
    have hk' : M k ≠ 0 := by simpa using hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [zero_pow hk']), mul_zero]

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
