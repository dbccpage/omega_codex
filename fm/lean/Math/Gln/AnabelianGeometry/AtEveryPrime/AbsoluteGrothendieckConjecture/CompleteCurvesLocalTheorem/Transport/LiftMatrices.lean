import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.LiftMatrices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.TransportMatrix

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1)

theorem tr_lift_atEveryPrime (φ : X.F → X1.F) (hmul : ∀ v ∈ M.V, ∀ w ∈ M.V, φ (v * w) = φ v * φ w) (hc : ContinuousOn φ M.V) :
    ∃ g : M.up.V →* X1.P.F, Continuous g ∧ ∀ v : M.up.V, X1.pr (g v) = φ (X.pr v) := by
  have hU : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.oneRelatorUniversal p M.up.V M.up.b 1 := fun Q _ _ hQ z _ => M.up.ex.2.1 Q hQ z
  have hv : ∀ v : M.up.V, X.pr v ∈ M.V := fun v => (M.hV v).1 v.2
  choose z hz using fun r => X1.pr_surjective₅ (φ (X.pr (M.up.b r)))
  obtain ⟨g, g1, g2⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_lim p _ _ hU X1.P.F X1.P.hyp.1.2.2.1 z (map_one _)
  let t : M.up.V →* X1.F := MonoidHom.mk' (fun v => φ (X.pr v)) fun v w => by
    rw [Subgroup.coe_mul, map_mul, hmul _ (hv v) _ (hv w)]
  have e := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_uniq p _ _ hU (map_one _) X1.F X1.hyp.1.2.2.1 (X1.pr.comp g) t (X1.pr_cont.comp g1)
    (hc.comp_continuous (X.pr_cont.comp continuous_subtype_val) hv) fun r => by
      show X1.pr (g _) = _
      rw [g2, hz]; rfl
  exact ⟨g, g1, fun v => DFunLike.congr_fun e v⟩
variable {M M1}

theorem exists_fox_matrix_of_lift_atEveryPrime {act c up U act1 c1 up1 U1} (hD : Up.TransportRankOne.DataAtEveryPrime p M.up act c up U)
    (hD1 : Up.TransportRankOne.DataAtEveryPrime p M1.up act1 c1 up1 U1) (φ : X.F → X1.F) (hm : Set.MapsTo φ M.V M1.V)
    (hmul : ∀ v ∈ M.V, ∀ w ∈ M.V, φ (v * w) = φ v * φ w) (hc : ContinuousOn φ M.V) {h' : ℕ}
    (ψ : padicIntMvPowerSeries p M.h →+* padicIntMvPowerSeries p h') (ψ1 : padicIntMvPowerSeries p M1.h →+* padicIntMvPowerSeries p h')
    (hψ : ∀ k, ∀ f ∈ padicSeriesMaximalIdeal p M.h ^ k, ψ f ∈ padicSeriesMaximalIdeal p h' ^ k)
    (hψ1 : ∀ k, ∀ f ∈ padicSeriesMaximalIdeal p M1.h ^ k, ψ1 f ∈ padicSeriesMaximalIdeal p h' ^ k) (a : X.P.F → Fin h' → ℤ_[p])
    (ha : ∀ i, IsHom p M.up.V fun y => a y i) (h1 : ∀ v ∈ M.up.V, ψ (th p (M.up.ab v)) = th p (a v))
    (h2 : ∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X1.pr v1 = φ (X.pr v) → ψ1 (th p (M1.up.ab v1)) = th p (a v)) :
    ∃ Φ : Matrix (Fin M1.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p h'),
      (∀ r, ∃ v1 ∈ M1.up.V, X1.pr v1 = φ (X.pr (M.up.b r)) ∧ (fun i => Φ i r) = fun i => ψ1 (M1.D v1 i)) ∧
      ∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X1.pr v1 = φ (X.pr v) → ∃ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X1.P.x,
        (fun i => ψ1 (M1.D v1 i)) - Φ *ᵥ (fun r => ψ (M.D v r)) = fun i => ψ1 (M1.D y i) := by
  obtain ⟨g, g1, g2⟩ := tr_lift_atEveryPrime M φ hmul hc
  have hg : ∀ v, g v ∈ M1.up.V := fun v => (M1.hV _).2 (by rw [g2]; exact hm ((M.hV v).1 v.2))
  have hF := hD.2.1
  have hF1 := hD1.2.1
  let Φ : Matrix (Fin M1.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p h') := Matrix.of fun i r => ψ1 (M1.D (g (M.up.b r)) i)
  have key : ∀ (v : M.up.V) i, ψ1 (M1.D (g v) i) = (Φ *ᵥ fun r => ψ (M.D v r)) i := fun v i =>
    crossedMap_ext_of_basis (p := p) (h := h') M.up.ex.2.1 (a := fun v : M.up.V => a v) (fun v w => abelianCoords_mul ha v.2 w.2)
      (isLocallyConstant_toZModPow_of_isHom₂ ha) (E1 := fun v : M.up.V => ψ1 (M1.D (g v) i))
      (E2 := fun v : M.up.V => (Φ *ᵥ fun r => ψ (M.D v r)) i)
      (fun v w => by
        rw [map_mul g, show M1.D (g v * g w) = _ from hF1.1 _ (hg v) _ (hg w), Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, map_add, map_mul, h2 v v.2 _ (hg v) (g2 v)])
      (fun v w => by
        rw [Subgroup.coe_mul, show M.D (v * w) = _ from hF.1 _ v.2 _ w.2, ← h1 v v.2]
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm])
      (fun k => tr_lc hψ1 k ((hF1.2.2.2.1 k i).comp_continuous (g1.subtype_mk hg)))
      (fun k => by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
        exact (isLocallyConstant_pi_fin fun r => tr_lc hψ k (hF.2.2.2.1 k r)).comp
          fun x => ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p h' ^ k) (Φ i r) * x r)
      (fun r => by
        rw [show M.D (M.up.b r) = _ from Up.TransportRankOne.Tra.foxDerivative_basis_atEveryPrime M.up act c up U hD r]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite ψ, Φ]) v
  refine ⟨Φ, fun r => ⟨_, hg _, g2 _, rfl⟩, fun v hv v1 hv1 e => ?_⟩
  have hy : v1 * (g ⟨v, hv⟩)⁻¹ ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X1.P.x := (X1.pr_ker _).1 (by
    rw [map_mul, map_inv, g2, e, mul_inv_cancel])
  refine ⟨_, hy, funext fun i => ?_⟩
  have e2 := hF1.1 _ (M1.up.cap.1 hy) _ (hg ⟨v, hv⟩)
  rw [inv_mul_cancel_right, M1.up.cap.2 _ hy, binomialMonomial_zero, one_smul] at e2
  rw [Pi.sub_apply, ← key ⟨v, hv⟩ i, show M1.D v1 = _ from e2, Pi.add_apply, map_add, add_sub_cancel_right]
variable (y : SymAtEveryPrime M M1)

def tr_inv_atEveryPrime : X1.F → X.F := Function.invFunOn y.φ M.V

theorem tr_inv_mem_atEveryPrime {w : X1.F} (hw : w ∈ M1.V) : tr_inv_atEveryPrime y w ∈ M.V := Function.invFunOn_mem (y.bij.surjOn hw)

theorem tr_phi_inv_atEveryPrime {w : X1.F} (hw : w ∈ M1.V) : y.φ (tr_inv_atEveryPrime y w) = w := y.bij.invOn_invFunOn.2 hw

theorem tr_inv_phi_atEveryPrime {v : X.F} (hv : v ∈ M.V) : tr_inv_atEveryPrime y (y.φ v) = v := y.bij.invOn_invFunOn.1 hv

theorem tr_inv_mul_atEveryPrime {w w' : X1.F} (hw : w ∈ M1.V) (hw' : w' ∈ M1.V) :
    tr_inv_atEveryPrime y (w * w') = tr_inv_atEveryPrime y w * tr_inv_atEveryPrime y w' := by
  refine y.bij.injOn (tr_inv_mem_atEveryPrime y (M1.V.mul_mem hw hw')) (M.V.mul_mem (tr_inv_mem_atEveryPrime y hw) (tr_inv_mem_atEveryPrime y hw')) ?_
  rw [tr_phi_inv_atEveryPrime y (M1.V.mul_mem hw hw'), y.mul _ (tr_inv_mem_atEveryPrime y hw) _ (tr_inv_mem_atEveryPrime y hw'), tr_phi_inv_atEveryPrime y hw,
    tr_phi_inv_atEveryPrime y hw']

theorem tr_up_ex_atEveryPrime (M : ModAtEveryPrime X) {v : X.F} (hv : v ∈ M.V) : ∃ u ∈ M.up.V, X.pr u = v := by
  obtain ⟨u, rfl⟩ := X.pr_surjective₅ v
  exact ⟨u, (M.hV u).2 hv, rfl⟩

theorem tr_inv_cont_atEveryPrime : ContinuousOn (tr_inv_atEveryPrime y) M1.V := by
  have hV : (M.V : Set X.F) = X.pr '' M.up.V :=
    Set.ext fun v => ⟨fun hv => tr_up_ex_atEveryPrime M hv, by rintro ⟨u, hu, rfl⟩; exact (M.hV u).1 hu⟩
  have : CompactSpace M.V := isCompact_iff_compactSpace.mp (by
    rw [hV]; exact (M.up.V.isClosed_of_isOpen M.up.ex.1).isCompact.image X.pr_cont)
  have hc : Continuous fun v : M.V => (⟨y.φ v, y.bij.mapsTo v.2⟩ : M1.V) :=
    (continuousOn_iff_continuous_domRestrict.mp y.cont).subtype_mk _
  have hbij : Function.Bijective fun v : M.V => (⟨y.φ v, y.bij.mapsTo v.2⟩ : M1.V) :=
    ⟨fun a b hab => Subtype.ext (y.bij.injOn a.2 b.2 (congrArg Subtype.val hab)),
      fun w => ⟨⟨tr_inv_atEveryPrime y w, tr_inv_mem_atEveryPrime y w.2⟩, Subtype.ext (tr_phi_inv_atEveryPrime y w.2)⟩⟩
  let H := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have e : (fun w : M1.V => (⟨tr_inv_atEveryPrime y w, tr_inv_mem_atEveryPrime y w.2⟩ : M.V)) = H.symm := by
    funext w
    refine (H.symm_apply_eq.mpr ?_).symm
    exact Subtype.ext (tr_phi_inv_atEveryPrime y w.2).symm
  have h2 : Continuous fun w : M1.V => (⟨tr_inv_atEveryPrime y w, tr_inv_mem_atEveryPrime y w.2⟩ : M.V) := by
    rw [e]; exact H.symm.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp h2)

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
