import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.MultiplicityMonotone
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspSectionMultiplicities

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (GaussField₂ Hol Tors val es expSeries_add₅ expSeries_zero₅ Eqv onZ onS dd dZ chi form toV beta ThetaConnection IsEig Eig KK EigBasis eps)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent)

noncomputable section
open Matrix
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem exists_group_multiplicity_le_twist_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) (z : PtAtEveryPrime M) :
    ∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ y,
      z.m y ≤ z.m (z.G.io (chi p u) * σ y) := by
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, PtAtEveryPrime.β, hcz]
  obtain ⟨⟨j, hj, -⟩, -, -, hE⟩ := restrictionToSigmaRingHom_holds p M.d M.e c up z.G.CC z.G.io z.G.θ
  rw [eβ] at hj hE
  obtain ⟨H0, H1, n1, c', hGal, hSen⟩ := hB.2
  obtain ⟨t, u0, hL⟩ := hSen.2.2.2.2.1
  have hE' := (hE act t u0 hB.1 hL).2.2
  let jz : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ z.G.io z.β f := fun f => hj _
  obtain ⟨g, n, α, β, y0, hM, hC⟩ := eucl_Mark_atEveryPrime X M
  obtain ⟨a, s, H, hHo, hH, hF⟩ := eucl_fam_atEveryPrime z hEx hGr hEg hM hC
  obtain ⟨x, w, i0, hE1, -⟩ := eucl_basis_atEveryPrime z hGr
  have hle : H1 ≤ act.G := hSen.2.1.trans hGal.1.2
  refine ⟨H1 ⊓ H, ⟨hSen.1.inter hHo, fun σ hσ => hG.2.1 (hle hσ.1), fun σ hσ => hG.2.2.1 σ (hle hσ.1),
    fun σ hσ => hG.2.2.2 σ (hle hσ.1)⟩, fun σ u hu hσ y => ?_⟩
  have : FiniteDimensional z.G.CC (KK z.β z.T (fun r => M.ab (M.b r)) y) := eucl_fin_atEveryPrime z hGr y
  have : FiniteDimensional z.G.CC (KK z.β z.T (fun r => M.ab (M.b r)) (z.G.io (chi p u) * σ y)) :=
    eucl_fin_atEveryPrime z hGr _
  have hA' := restrictionEquivariance_holds p M.d M.e act c up hB.1 z.G.CC z.G.io z.G.θ σ u (hle hu.1) hσ.2.1 hσ.2.2
  rw [eβ] at hA'
  have h4 : ∀ f, rescaleMapHom σ (z.G.io (chi p u)) (jz f) = jz (openActionSubst p act u f) := fun f => by
    rw [hjz, hjz, onZ, onZ, map_substAction_eq_inertiaAction_map]
    exact hA' _
  have hu' := fun f => hH f ⟨u, hP.1 (hle hu.1)⟩ hu.2
  refine eucl_can (T0 := z.T0) hF hE1.1 (fun v hv => ?_) σ hσ.1 (by rw [z.G.io_norm, norm_chi_eq_one]) (fun a => ?_)
    (U := jz.mapMatrix (U u)) (V := jz.mapMatrix ((U u⁻¹).map (openActionSubst p act u))) ?_ (fun i k => ?_) ?_
    (fun v hv => ?_) (fun f => ?_) y fun f => eucl_cls_atEveryPrime z hG (hle hu.1) hσ (hu' f).2.2.2 y
  · rw [← cuspSections_eq_span_range_atEveryPrime z hC]
    exact (eucl_grd_atEveryPrime z hGr).2.2.1 v ((eucl_dot_atEveryPrime z v).trans hv)
  · obtain ⟨v, hv1, rfl⟩ := hP.2.2.2.1 a
    exact ⟨_, eucl_β_act_atEveryPrime z hG ⟨u, hP.1 (hle hu.1)⟩ (hle hu.1) hσ hv1⟩
  · rw [← map_mul, ← hGal.2.2.1 u (hSen.2.1 hu.1) u⁻¹ (H0.inv_mem (hSen.2.1 hu.1)), mul_inv_cancel, hGal.2.1, map_one]
  · show Hol z.β (jz (U u i k))
    rw [hjz]
    exact eucl_hol_atEveryPrime z _
  · have h1 := congrArg j.mapMatrix ((hSen.2.2.2.2.2 t u0 hL).1 u hu.1)
    rw [map_mul, map_add, map_mul] at h1
    have e1 : j.mapMatrix (cocycleOverPadicComplex p U u) = jz.mapMatrix (U u) := by
      rw [cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc]
      rfl
    have e2 : j.mapMatrix M.T = z.T0 := Matrix.ext fun i k => hj _
    have e3 : j.mapMatrix (M.T.map (semilinearSeriesAction₂ p act u)) = z.T0.map (rescaleMapHom σ (z.G.io (chi p u))) :=
      Matrix.ext fun i k => (hj _).trans (hA' _).symm
    have e4 : j.mapMatrix ((cocycleOverPadicComplex p U u).map (senDerivation₂ p M.d M.e c t)) =
        (jz.mapMatrix (U u)).map fun f => PowerSeries.X * PowerSeries.derivative (R := z.G.CC) f := by
      rw [← e1]
      exact Matrix.ext fun i k => (hj _).trans ((hE' _).trans (by rw [← hj]; rfl))
    rwa [e1, e2, e3, e4] at h1
  · have h5 : ∀ r, es (z.β (M.ab (M.b r))) - 1 = jz (eucl_φ_atEveryPrime M r) := fun r => by
      rw [map_sub, map_one, hjz, eucl_th_atEveryPrime]
    have h6 := congrArg (rescaleMapHom σ (z.G.io (chi p u))) hv
    simp only [dd, h5, map_sum, map_mul, h4, map_zero, ← boundary_equivariant_of_isFoxDerivationMatrix_atEveryPrime M hP hX u (hle hu.1), Finset.mul_sum] at h6
    simp only [dd, h5, Matrix.mulVec, dotProduct, Finset.sum_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Finset.sum_comm, ← h6]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · refine ⟨jz (MvPowerSeries.C (inertiaCyclotomicCharVal p u) * th p (M.ab (s f u))), IsUnit.map jz
      ((IsUnit.map MvPowerSeries.C (Units.isUnit _)).mul (W71.Du.groupElementUnit (M.ab (s f u))).isUnit), funext fun r => ?_⟩
    have h5 := congrArg jz (congrFun ((hX.2.2.2.2 ⟨u, hP.1 (hle hu.1)⟩ (hle hu.1) _ (y0 f).2).symm.trans
      (hu' f).2.2.1) r)
    simp only [← hjz, h4, Pi.smul_apply, smul_eq_mul, ← map_mul jz]
    refine Eq.trans ?_ h5
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    rfl

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
