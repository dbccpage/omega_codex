import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenMatrixAtOrigin.CuspVector
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.StatementNotation

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane (SrcAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : ClosedSurfaceClasses.Up.L0.CtxAtEveryPrime p} {M : ClosedSurfaceClasses.Up.L0.ModAtEveryPrime X} {z : ClosedSurfaceClasses.Up.L0.PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem exists_ringHom_eq_onP_and_iwasawaToPlane_atEveryPrime (ho : s.OnP) : ∃ (j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC) (jz : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC),
    s.onP = j ∧ s.iwasawaToPlane = jz := by
  obtain ⟨j, hj, -⟩ := ho.1
  exact ⟨j, j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)), funext fun f => (hj f).symm, funext fun f => (hj _).symm⟩

include s in
theorem D_rho_eq_chi_smul_of_atCusp_atEveryPrime (hV : ∀ u, u ∈ M.V) {y : X.F} (hy : M.ab y = 0) (hc : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ y) (σ : X.H0) :
    M.D (X.ρ σ y) = (MvPowerSeries.C (AbsoluteGrothendieck.SenDataFromTilt.Stmt.inertiaCyclotomicCharVal p σ) : padicIntMvPowerSeries p M.h) • M.D y := by
  obtain ⟨e, -, he1, he⟩ := hc
  have h0 : ∀ a, M.ab (e (Multiplicative.ofAdd a)) = 0 := fun a => funext fun i =>
    additive_padicInt_eq_zero_of_map_one (fun a => M.ab (e (Multiplicative.ofAdd a)) i) (fun a b => by
      rw [ofAdd_add, map_mul]; exact (s.pair.2.2.1 i).2 _ (hV _) _ (hV _)) (by rw [he1, hy]; rfl) a
  have hth : th p (0 : M.B) = 1 := AbsoluteGrothendieck.TransportRankOne.Pair.th_zero_eq_one
  rw [he σ]
  funext r
  ext I
  rw [← sub_eq_zero]
  refine additive_padicInt_eq_zero_of_map_one (fun a => MvPowerSeries.coeff I (M.D (e (Multiplicative.ofAdd a)) r) -
    MvPowerSeries.coeff I (((MvPowerSeries.C a : padicIntMvPowerSeries p M.h) • M.D y) r)) (fun a b => ?_) (by simp [he1]) _
  have h := s.fox.1 _ (hV (e (Multiplicative.ofAdd a))) _ (hV (e (Multiplicative.ofAdd b)))
  rw [h0, hth, one_smul, ← map_mul, ← ofAdd_add] at h
  simp only [h, map_add, add_smul, Pi.add_apply]
  ring

theorem eigP_zero_cusp_vector_atEveryPrime (ho : s.OnP) (hJ : ClosedSurfaceClasses.UnconditionalSenOperator.SenEigenvalueOnJetsAtOneAtEveryPrime p) (hp : 2 ≤ p) (hV : ∀ u, u ∈ M.V) {y : X.F} (hy : M.ab y = 0)
    (hc : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ y) : IsThetaEigenvector s.T 0 fun r => s.iwasawaToPlane (M.D y r) := by
  obtain ⟨t, u, hl⟩ := s.sen.2.2.2.2.1
  obtain ⟨j, jz, hj, -⟩ := exists_ringHom_eq_onP_and_iwasawaToPlane_atEveryPrime s ho
  have key : ∀ r, senDerivation₂ p M.d M.e s.c t (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D y r)) +
      M.T.mulVec (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D y r)) r = MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D y r) := by
    intro r
    ext I
    have h := hJ hp M.d M.e M.R s.act s.c s.up s.U M.T (isFreeSenModule_of_isFreeSenModuleWith ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩) s.act.G
      (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D y r)) 1 (multiIndexTotalDegree I) s.act.G_open (fun σ hσ r I _ => by
        have h1 := s.fox.2.2.2.2 ⟨σ, s.pair.1 hσ⟩ hσ y (hV y)
        rw [D_rho_eq_chi_smul_of_atCusp_atEveryPrime s hV hy hc] at h1
        have h2 := congrArg (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) (congrFun h1 r)
        have h3 : semilinearVectorAction₂ p s.act s.U σ (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D y r)) r =
            MvPowerSeries.map (GaussFieldAbelConverse.zc p) (auxiliaryActionDatum p s.act s.U σ (M.D y) r) := by
          simp only [semilinearVectorAction₂, auxiliaryActionDatum, cocycleOverPadicComplex, ← ConstantClassPlane.Top.rankOneBaseCp_iota₂, O.semilinearSeriesAction_map_iota, Matrix.mulVec, dotProduct, map_sum,
            map_mul, Matrix.map_apply]
        rw [h3]
        refine (congrArg _ h2.symm).trans ?_
        rw [Pi.smul_apply, smul_eq_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.coeff_C_mul, zpow_one]
        rfl) t u hl r I le_rfl
    rw [h, Int.cast_one, one_mul]
  intro r
  have h := congrArg s.onP (key r)
  rw [hj, map_add, ← hj, ho.2.2.2.2.1 t u hl] at h
  rw [map_zero, zero_mul, add_zero, one_mul]
  refine Eq.trans ?_ h
  simp only [ThP, Up.ConstantClassPlane.SrcAtEveryPrime.T, Up.ConstantClassPlane.SrcAtEveryPrime.iwasawaToPlane, hj, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

include s in
theorem constantCoeff_D_cusp_eq_zero_atEveryPrime {g : ℕ} {α β : Fin g → M.V} {y : Fin 1 → M.V} (h : rel α β y = 1) (r : Fin M.R) :
    MvPowerSeries.constantCoeff (M.D (y 0) r) = 0 :=
  additive_cusp_eq_zero_of_rel_eq_one h (fun u : M.V => MvPowerSeries.constantCoeff (M.D u r)) fun u v => by
    have h1 := congrFun (s.fox.1 u u.2 v v.2) r
    rw [Subgroup.coe_mul, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, one_mul]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
