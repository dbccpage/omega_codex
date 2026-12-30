import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.SurfaceGroupDuality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.FormDifferentialEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.W71.EigensectionDuality₂ AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (FunAuxiliaryStatement RestrictionToSigmaRingHom es expSeriesUnit dd onZ val Hol Eqv)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cusp_vector_add_X_smul_of_mem_KY_atEveryPrime (hFun : FunAuxiliaryStatement p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC)
    {w : Fin M.FreeModuleRank → PowerSeries z.G.CC} (hw : w ∈ z.ConstantCoeffKernelModCusps x) :
    w ∈ z.K x ∧ ∃ c ∈ z.C, ∃ v, w = c + (PowerSeries.X : PowerSeries z.G.CC) • v := by
  obtain ⟨-, -, -, -, hv1, -⟩ := hFun z.G.CC z.G.io M.h z.β z.G.io_norm (Up.W71.Ch.point_beta_eq_sum_single₂_atEveryPrime z.up)
  let ev : (Fin M.FreeModuleRank → PowerSeries z.G.CC) →ₗ[z.G.CC] (Fin M.FreeModuleRank → z.G.CC) :=
    LinearMap.pi fun r => (PowerSeries.coeff 0).comp (LinearMap.proj r)
  have hev : ∀ v : Fin M.FreeModuleRank → PowerSeries z.G.CC, ev v = fun r => PowerSeries.constantCoeff (v r) :=
    fun v => funext fun r => PowerSeries.coeff_zero_eq_constantCoeff_apply (v r)
  have h1 : z.Cv 1 ≤ (z.C.restrictScalars z.G.CC).map ev := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨y, hy, rfl⟩, ?_⟩
    rw [hev]
    funext r
    have q := hol_th_atEveryPrime hFun z.up (M.D y r)
    rw [iwasawaRestrictToSigma_apply_atEveryPrime] at q
    exact (hv1 _ q).symm
  have h2 : z.ConstantCoeffKernelModCusps x ≤ z.K x ⊓ (z.Cv 1).comap ev := by
    refine Submodule.span_le.mpr fun v hv => ⟨hv.1, ?_⟩
    show ev v ∈ z.Cv 1
    rw [hev]
    exact hv.2
  obtain ⟨c, hc, q⟩ := h1 (h2 hw).2
  have h3 : ∀ r, PowerSeries.constantCoeff ((w - c) r) = 0 := fun r => by
    have q1 := congrFun q r
    rw [hev, hev] at q1
    rw [Pi.sub_apply, map_sub]
    exact sub_eq_zero.mpr q1.symm
  choose v hv using fun r => PowerSeries.X_dvd_iff.mpr (h3 r)
  refine ⟨(h2 hw).1, c, hc, v, ?_⟩
  rw [← show w - c = (PowerSeries.X : PowerSeries z.G.CC) • v from funext hv, add_sub_cancel]

theorem classDuality_closed_surface_atEveryPrime (hDA : Up.L0.DualityThetaCompatibilityAtEveryPrime p) (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hB : ProPSurfaceGroupDuality.BaseStatement)
    (hCo : ProPSurfaceGroupDuality.CompactSupportCohomologyCone) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hEx : Up.L0.MarkedGroupDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p)
    (hCL : Up.L0.ClassesOfPointAtEveryPrime p) (hCuS : CuspStatementAtEveryPrime p) : ClassDualityAtEveryPrime p := by
  intro X M z g n α β y s u hM hCu hs hu
  obtain ⟨hrel, hl1, hl2, hBh⟩ := exists_chain_lifts_kernel_relator_atEveryPrime hL hF hC hB hFun z.up α β y s u hM hs hu
  refine ⟨hrel, hl1, hl2, ?_⟩
  obtain ⟨⟨xs, ws, i0, hE, -, h0, h1⟩, -, hβ, -⟩ := hCL X.P M.up z.up
  obtain ⟨hops, -, -, -, -, -, hL3, -⟩ := hFun z.G.CC z.G.io M.h z.up.β z.G.io_norm hβ
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties z.up.β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  obtain ⟨r0, hr0⟩ : ∃ r, es (z.up.β (M.up.ab (M.up.b r))) - 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    simp only [dd, hn, mul_zero, Finset.sum_const_zero] at h0
    exact PowerSeries.X_ne_zero h0.symm
  obtain ⟨N, hN, hd, hode⟩ := form_equation_on_eigensections_atEveryPrime hDA hEx hO hFun hL hF hC hB z.up α β y s u hM hCu hs hu r0 hr0
  let A : ProPSurfaceGroupDuality.Gen g n → Fin M.FreeModuleRank → PowerSeries z.G.CC := fun t r => iwasawaRestrictToSigmaAtEveryPrime z.up (M.D (s t) r)
  let G : Fin M.FreeModuleRank → ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC := fun i t => iwasawaRestrictToSigmaAtEveryPrime z.up (N i t)
  have hLift : ∀ k w, LiftAtEveryPrime p z s k w ↔ chainImage A k = w := fun k w => by
    simp only [LiftAtEveryPrime, funext_iff, chainImage, A, iwasawaRestrictToSigma_apply_atEveryPrime]
    exact forall_congr' fun r => eq_comm
  have hι : ∀ t, PowerSeries.rescale (-1 : z.G.CC) (u t : PowerSeries z.G.CC) =
      ((u t)⁻¹ : (PowerSeries z.G.CC)ˣ) := fun t => by
    rw [hu]
    exact rescale_neg_one_es _
  have hR : chainImage A (ProPSurfaceGroupDuality.rho u) = 0 := (hLift _ _).mp (lift_relator_zero_atEveryPrime hL hF hC hB hFun z.up α β y s u hM hs hu)
  have hG : ∀ i r, ∑ t, G i t * A t r = if i = r then 1 else 0 := fun i r => by
    have q := congrArg (iwasawaRestrictToSigmaAtEveryPrime z.up) (hN i r)
    rw [map_sum, apply_ite (iwasawaRestrictToSigmaAtEveryPrime z.up), map_one, map_zero] at q
    exact (Finset.sum_congr rfl fun t _ => (map_mul (iwasawaRestrictToSigmaAtEveryPrime z.up) _ _).symm).trans q
  obtain ⟨-, -, -, -, hy, -, -, hz⟩ := (hCuS X M).2 g n α β y hM hCu
  obtain ⟨a, t, H, xc, wc, -, -, hwc, -, -, -, hzC, -, hx⟩ := hz z
  have hsx : ∀ c, s (ProPSurfaceGroupDuality.gx c) = y c := fun c => by rw [hs]; rfl
  have hcu : ∀ c, u (ProPSurfaceGroupDuality.gx c) = 1 := fun c => by
    rw [hu, hsx, M.up.cap.2 _ (hy c), show z.β 0 = 0 from l0]
    exact AbsoluteGrothendieck.W71.Du.esU_zero
  have hmem : ∀ w, w ∈ z.C ↔ ∃ k, isCuspChain k ∧ chainImage A k = w := fun w => by
    rw [hzC, ← mem_span_cusps_iff_exists_cuspChain, show wc = fun c => A (ProPSurfaceGroupDuality.gx c) from funext fun c => funext fun r => by
      rw [hwc]
      show _ = iwasawaRestrictToSigmaAtEveryPrime z.up (M.D (s (ProPSurfaceGroupDuality.gx c)) r)
      rw [hsx, iwasawaRestrictToSigma_apply_atEveryPrime]
      rfl]
  obtain ⟨a1, a2⟩ := eigensection_pairing_abstract hF hB hCo hc hL3 u A G hrel hι (fun k q => hl2 k ((hLift k 0).mpr q)) hR hG hd
    (fun i t => hol_th_atEveryPrime hFun z.up _) hBh hode hE.1 h0 h1
  refine ⟨fun _ _ w w' => PowerSeries.coeff 1 (sectionInducedForm u G w w'),
    fun x x' w hw w' hw' => ⟨fun k k' q q' => (a1 x x' w hw w' hw').1 k k' ((hLift _ _).mp q) ((hLift _ _).mp q'),
      (a1 x x' w hw w' hw').2⟩,
    fun x => ⟨fun w hw => ⟨fun h => ?_, fun h w' hw' => ?_⟩, (a2 x).2, fun w hw w' hw' => ?_⟩⟩
  · obtain ⟨c, hc0, hk⟩ := (a2 x).1 w hw h
    exact (hx x).2.2.1 w hw c hc0 ((hmem _).mpr hk)
  · obtain ⟨k, hk, q⟩ := (hmem w).mp h.2
    have q1 := congrArg (PowerSeries.coeff 1) ((a1 x x w hw w' hw').1 k _ q (projection_lift_eq_self hG w'))
    rw [coeff_one_C_mul_X_mul_es] at q1
    have q2 : PowerSeries.coeff 1 (ProPSurfaceGroupDuality.bf u k ((PowerSeries.rescale (-1 : z.G.CC)) ∘ seriesSectionLift G w')) = 0 := by
      rw [bf_eq_zero_of_cusp_chain_left hCo u hrel hcu hk, map_zero]
    exact q1.symm.trans q2
  · obtain ⟨m, c, hc1, v, e⟩ := cusp_vector_add_X_smul_of_mem_KY_atEveryPrime hFun z x hw
    obtain ⟨m', c', hc1', v', e'⟩ := cusp_vector_add_X_smul_of_mem_KY_atEveryPrime hFun z x hw'
    obtain ⟨k, hk, q⟩ := (hmem c).mp hc1
    obtain ⟨k', hk', q'⟩ := (hmem c').mp hc1'
    have el : ∀ (k0 : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC) (v0 : Fin M.FreeModuleRank → PowerSeries z.G.CC),
        chainImage A (k0 + (PowerSeries.X : PowerSeries z.G.CC) • seriesSectionLift G v0) =
          chainImage A k0 + (PowerSeries.X : PowerSeries z.G.CC) • v0 := fun k0 v0 => by
      rw [chainImage_add, chainImage_smul, projection_lift_eq_self hG]
    have q1 := congrArg (PowerSeries.coeff 1) ((a1 x x w m w' m').1
      (k + (PowerSeries.X : PowerSeries z.G.CC) • seriesSectionLift G v) (k' + (PowerSeries.X : PowerSeries z.G.CC) • seriesSectionLift G v')
      ((el k v).trans (by rw [q, ← e])) ((el k' v').trans (by rw [q', ← e'])))
    have q2 := coeff_one_bf_cusp_chains_eq_zero hCo u hrel hcu hk hk' (seriesSectionLift G v) (seriesSectionLift G v')
    rw [coeff_one_C_mul_X_mul_es] at q1
    exact q1.symm.trans q2

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
