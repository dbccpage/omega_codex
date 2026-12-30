import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenMatrixAtOrigin.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenOperatorStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenMatrixAtOrigin.Idempotent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.ActionCommutesWithDifferential

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses Matrix

noncomputable section

theorem senMatrixAtOrigin_of_senOperatorHypotheses_atEveryPrime (p : ℕ) [Fact p.Prime] (hB : SenOperatorHypothesesAtEveryPrime p) : Org_Cut_atEveryPrime p := by
  classical
  intro X M z s H b ho g α β y hM T0 Δ hT0 hΔ
  obtain ⟨t, u, hl⟩ := s.sen.2.2.2.2.1
  obtain ⟨j, jz, hj, hjz⟩ := exists_ringHom_eq_onP_and_iwasawaToPlane_atEveryPrime s ho
  have hD := Up.ConstantClassPlane.ActionCommutesDifferential₂.action_commutes_deriv_atEveryPrime p hB.dh X.P M.up z.up s t u hl
  have hall : ∀ u, u ∈ M.up.V := fun u => (M.hV u).2 (hM.top ▸ trivial)
  have hy0 : M.up.ab (y 0) = 0 := M.up.cap.2 _ hM.rad
  have e0 : T0 = (M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p]))).map s.G.io := by
    rw [hT0]
    ext a c
    have : s.CorrectedPlaneSenMatrix a c = s.onP (M.T a c + if a = c then OpenSubgroupModule.lg p M.lam else 0) := by
      simp only [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.CorrectedPlaneSenMatrix, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.T, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply,
        hj, map_add]
      split_ifs
      · rfl
      · rw [map_zero]
    simp only [Matrix.map_apply]
    rw [this, ho.2.2.2.2.2.2.2.2, map_add]
    split_ifs
    · rw [Q.TorsionPointFibre.constantCoeff_lg_eq_zero, add_zero]
    · rw [map_zero, add_zero]
  have e1 : Δ = (Matrix.of fun (i : Fin M.h) (r : Fin M.FreeModuleRank₂) => GaussFieldAbelConverse.zc p (s.δ r i)).map s.G.io := hΔ
  obtain ⟨h1, L, h2⟩ := senMatrixAtOrigin_recovered_from_image_atEveryPrime s hM.one hM.top hM.full _ rfl
  obtain ⟨TB, h3⟩ := exists_linear_term_at_origin s.ht hl M.T s.δ hD
  refine ⟨?_, ⟨L.map s.G.io, TB.map s.G.io, ?_, ?_⟩, funext fun r => ?_, fun v => ?_, fun σ => ?_⟩
  · rw [e0, ← Matrix.map_mul, h1]
  · rw [e0, e1, ← Matrix.map_mul, ← Matrix.map_mul, h2]
  · rw [e0, e1, ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (fun A : Matrix (Fin M.h) (Fin M.FreeModuleRank₂) ℂ_[p] => A.map s.G.io) h3
  · have := eigP_zero_cusp_vector_atEveryPrime s ho hB.jet b.p3 hall hy0 hM.sec r
    rw [map_zero, zero_mul, add_zero, one_mul] at this
    exact this
  · refine ConstantClassPlane.Top.planeBoundary_theta_of_generators _ _ _ _ (fun r => ?_) v
    have h := congrArg s.onP (hD r)
    rw [ho.2.2.2.2.1 t u hl] at h
    have h2 : ∀ a, j (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p a)) = ex (s.β a) (s.γ a) := fun a => by
      rw [← hj]; exact ho.2.1 a
    rw [hj, map_sum, h2] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_sub, map_one, h2, ← hj]
    rfl
  · have h4 := s.fox.2.2.2.2 ⟨_, s.pair.1 (s.O.res_mem σ)⟩ (s.O.res_mem σ) (y 0) (y 0).2
    rw [D_rho_eq_chi_smul_of_atCusp_atEveryPrime s hall hy0 hM.sec] at h4
    funext r
    have h5 := congrArg s.iwasawaToPlane (congrFun h4 r)
    obtain ⟨j', hj1, hj2⟩ := ho.1
    have h6 : s.iwasawaToPlane (MvPowerSeries.C (inertiaCyclotomicCharVal p (s.O.res σ))) = kC (s.ck σ) := by
      rw [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.iwasawaToPlane, MvPowerSeries.map_C, ← hj1, hj2, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.ck, s.O.chi_eq]
    simp only [cuPAtEveryPrime, ← ho.2.2.2.2.2.2.1 σ, Pi.smul_apply, smul_eq_mul, ← h6]
    rw [hjz] at h5 ⊢
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul] at h5
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact h5.symm

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
