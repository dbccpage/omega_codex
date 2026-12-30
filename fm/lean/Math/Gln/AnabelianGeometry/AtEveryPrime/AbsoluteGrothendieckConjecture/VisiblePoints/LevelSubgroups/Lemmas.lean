import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.ClassesAndPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex


namespace AbsoluteGrothendieck.W80.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Th AbsoluteGrothendieck.W72.Step AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

theorem twisted_cocycle_D_mul_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) (r : Fin M.R) :
    M.D (v * w) r = M.D v r + th p (M.ab v) * M.D w r := by
  obtain ⟨-, -, act, -, -, U, -, hD, -⟩ := M.ex
  exact congrFun (hD.1 v hv w hw) r

theorem level_ab_mul_eq_add_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := M.ex
  exact abelianCoords_mul hP.2.2.1 hv hw

theorem level_ab_inv_eq_neg_atEveryPrime {v : X.F} (hv : v ∈ M.V) : M.ab v⁻¹ = -M.ab v := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := M.ex
  have := level_ab_mul_eq_add_atEveryPrime M hv (M.V.inv_mem hv)
  rw [mul_inv_cancel, abelianCoords_one hP.2.2.1] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem ab_eq_zero_of_constantCoeff_eq_zero_atEveryPrime {v : X.F} (hv : v ∈ M.V) (h : ∀ r, MvPowerSeries.constantCoeff (M.D v r) = 0) : M.ab v = 0 := by
  obtain ⟨-, hb, act, -, -, U, hP, hD, -⟩ := M.ex
  have h1 : ∀ r, padicAbelianization hb ⟨v, hv⟩ r = 0 := fun r => by
    have := hom_eq_sum_mul_padicAbelianization hb (fun u : M.V => MvPowerSeries.constantCoeff (M.D u r))
      (fun u w => by
        show MvPowerSeries.constantCoeff (M.D (u * w) r) = _
        rw [twisted_cocycle_D_mul_atEveryPrime M u.2 w.2, map_add, map_mul, constantCoeff_binomialMonomial, one_mul])
      (fun k => by
        refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
        filter_upwards [(hD.2.2.2.1 k r).eventually_eq u] with u' hu'
        have := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p k _).mp (Ideal.Quotient.eq.mp hu') 0
        rw [toZModPow_eq_iff_pow_dvd_sub₂]
        simpa using this) ⟨v, hv⟩
    have e : ∀ j, M.D (M.b j) = Pi.single j 1 := hD.2.1
    simp only [h r, e, Pi.single_apply, apply_ite MvPowerSeries.constantCoeff, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact this.symm
  have := ab_expand (ab := M.ab) hb hP.2.2.1 ⟨v, hv⟩
  simpa [h1] using this

theorem D_commutator_ne_zero_of_linearIndependent_atEveryPrime (z : PtAtEveryPrime M) {g1 g2 : X.F} (h1 : g1 ∈ M.V) (h2 : g2 ∈ M.V)
    (hl : LinearIndependent ℤ_[p] ![M.ab g1, M.ab g2]) (hc : M.D (g1 * g2 * g1⁻¹ * g2⁻¹) = 0) : False := by
  obtain ⟨i, j, hij⟩ := exists_minor_ne_zero_of_linearIndependent₃ hl
  have hcV : g1 * g2 * g1⁻¹ * g2⁻¹ ∈ M.V :=
    M.V.mul_mem (M.V.mul_mem (M.V.mul_mem h1 h2) (M.V.inv_mem h1)) (M.V.inv_mem h2)
  have hc0 : M.ab (g1 * g2 * g1⁻¹ * g2⁻¹) = 0 := ab_eq_zero_of_constantCoeff_eq_zero_atEveryPrime M hcV fun r => by simp [hc]
  let β : M.B → z.G.CC := fun a => z.G.zp (M.ab g1 i * a j - M.ab g1 j * a i)
  have hβ : ∀ a, β a = ∑ k, z.G.io (GaussFieldAbelConverse.zc p (a k)) * β (Pi.single k 1) := fun a => by
    show z.G.zp _ = ∑ k, z.G.zp (a k) * z.G.zp _
    simp only [← map_mul, ← map_sum, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1; ring
  have hth := (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p _ z.G.io _ β z.G.io_norm hβ).2.2.2.2.2.2.2.2.1
  refine hl.ne_zero 0 (ab_eq_zero_of_constantCoeff_eq_zero_atEveryPrime M h1 fun r => ?_)
  have e1 := twisted_cocycle_D_mul_atEveryPrime M hcV (M.V.mul_mem h2 h1) r
  rw [show g1 * g2 * g1⁻¹ * g2⁻¹ * (g2 * g1) = g1 * g2 by group, hc, hc0, binomialMonomial_zero, twisted_cocycle_D_mul_atEveryPrime M h1 h2,
    twisted_cocycle_D_mul_atEveryPrime M h2 h1] at e1
  have e2 := congrArg (th_J z.G.io β) e1
  have b1 : β (M.ab g1) = 0 := by simp [β, mul_comm]
  simp only [map_add, map_mul, Pi.zero_apply, map_zero, map_one, th_J_eq, hth, b1, expSeries_zero₅] at e2
  have e3 : (es (β (M.ab g2)) - 1) * onZ z.G.io β (M.D g1 r) = 0 := by linear_combination -e2
  have e4 : onZ z.G.io β (M.D g1 r) = 0 := (mul_eq_zero.mp e3).resolve_left fun h =>
    hij (gaussField_zp_injective z.G ((eq_zero_of_es_eq_one (sub_eq_zero.mp h)).trans (map_zero _).symm))
  have e5 := AbsoluteGrothendieck.W71.Ch.onZ_const (io := z.G.io) (β := β) (M.D g1 r)
  rw [e4, map_zero] at e5
  exact gaussField_zp_injective z.G (e5.symm.trans (map_zero _).symm)

theorem th_ne_one_of_ne_zero_atEveryPrime (z : PtAtEveryPrime M) {a : M.B} (ha : a ≠ 0) : th p a ≠ 1 := by
  intro h
  obtain ⟨-, ⟨c, hc, hc'⟩, hβ, -⟩ := AbsoluteGrothendieck.W71.classesOfPoint_holds₂_atEveryPrime p X M z
  have h1 := (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p _ z.G.io _ z.β z.G.io_norm hβ).2.2.2.2.2.2.2.2.1 a
  rw [h, ← th_J_eq, map_one] at h1
  exact ha (Eta.et_inj_atEveryPrime z hc hc' ((eq_zero_of_es_eq_one h1.symm).trans (Eta.et_zero_atEveryPrime z).symm))

end

end AbsoluteGrothendieck.W80.I
