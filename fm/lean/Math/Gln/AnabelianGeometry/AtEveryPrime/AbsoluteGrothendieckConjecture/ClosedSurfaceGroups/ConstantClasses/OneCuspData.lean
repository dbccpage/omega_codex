import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.OneCuspData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.CuspOfClassZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.CuspVector
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.PlaneFormStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.OneCuspMarking
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.ActionCommutesWithDifferential
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.ConstantClassGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.JetsAtOrigin
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.WeightOneLift
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.ProjectorBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.SpectralNorm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.CharacterDiscRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.PlaneRestrictionAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.BaseExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.NoPersistentConstantClass

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 (LeafExists EmbeddingStatement LeafBaseOverGaussFieldAtEveryPrime EtaEmbeddingNaturality IndependenceStatement ThetaEigenvalueOnJetsAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def constantClassHypothesesAtEveryPrime : Prop := LeafExists p ∧ Up.L0.MarkedGroupDataExistAtEveryPrime p ∧ EmbeddingStatement p ∧ LeafBaseOverGaussFieldAtEveryPrime p ∧ EtaEmbeddingNaturality p ∧ FunAuxiliaryStatement p ∧
  IndependenceStatement p ∧ ThetaEigenvalueOnJetsAtEveryPrime p ∧ BaseChangeStatement p ∧ Up.L0.ClassesOfPointAtEveryPrime p ∧ Up.L0.DualityThetaCompatibilityAtEveryPrime p

theorem exists_cusp_vector_data_atEveryPrime (H : constantClassHypothesesAtEveryPrime p) (hC1 : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hDu : ClassDualityAtEveryPrime p) (hDual : oneCuspPlaneFormAtEveryPrime p)
    {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (hn : X.P.n = 1) (hat : ∀ c, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.P.ρ (X.P.x c))
    (hV : M.V = ⊤) (hfull : ∀ v : M.V, M.ab (v : X.F) = 0 → ∀ φ ∈ HomsOfWeight₂ p X.ρ M.V 1, φ v = 0)
    (hx : z.Cl x) (hη : z.eta x = 0) (hne : ¬ Eqv z.β 0 x) :
    ∃ (D : PDcAtEveryPrime p M.h M.FreeModuleRank) (φ : z.G.CC →+* D.K), (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, D.β a = φ (z.β a)) ∧
      D.T.map restrictYZero = z.T.map (PowerSeries.map φ) ∧ (∀ r, D.δ r = M.δ r) ∧ D.x = φ x ∧ z.CuspSectionSpace x = ⊥ ∧
      ∃ w : Fin M.FreeModuleRank → PowerSeries z.G.CC, (∀ r, restrictYZero (D.cu r) = PowerSeries.map φ (w r)) ∧ (∀ r, Hol z.β (w r)) ∧
        (∀ r, PowerSeries.constantCoeff (w r) = 0) ∧ ∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ →
          z.Cv ψ = Submodule.span z.G.CC {fun r => val z.β ψ (w r)} := by
  obtain ⟨hLeaf, hEx, hEmb, hBase, hHyN, hFun, hInd, hJet, hBC, hCL, hDA⟩ := H
  have hBp := Up.ConstantClassPlane.no_persistent_constant_class_atEveryPrime p
  have hOnp := Up.ConstantClassPlane.Onp.op_main_atEveryPrime p
  have hOna : Up.ConstantClassPlane.Ona_Cut_atEveryPrime p := Up.ConstantClassPlane.Ona.characterDisc_restricts_to_levels_atEveryPrime
  have hGrp := Up.ConstantClassPlane.Grp.gr_of_atEveryPrime p (Up.ConstantClassPlane.Tf.tate_bound_and_no_twisted_invariants_atEveryPrime p) hBp hOnp hOna
  have hDth := Up.ConstantClassPlane.ActionCommutesDifferential.action_commutes_deriv_atEveryPrime p
  have hUd := Up.ConstantClassPlane.ActionCommutesDifferential.actionCommutesWithBoundary_holds_atEveryPrime p
  have hNorm := Up.ConstantClassPlane.Norm.plane_spectralNorm_statement_atEveryPrime p
  have hLg := Up.ConstantClassPlane.Lg.planeSplittingProjectorBound_holds_atEveryPrime p
  have hJets := Up.ConstantClassPlane.Jets.jets_at_origin_statement_atEveryPrime p
  have hLft := Up.ConstantClassPlane.Lft.lt_main_atEveryPrime p
  have hx' : z.up.RepresentsMarkedClass x := lt_of_lt_of_le hx (Nat.sub_le _ _)
  obtain ⟨s⟩ := Up.ConstantClassPlane.BaseExistence.exists_base_over_point_atEveryPrime p hEx hEmb hBase X.P M.up z.up
  have ho : s.OnP := hOnp X.P M.up z.up s ⊤ (hBp hFun hInd X.P M.up z.up s ⊤ isOpen_univ le_top)
  obtain ⟨W, hW, hjets⟩ := hJets hJet X.P M.up z.up s ho
  obtain ⟨G, κ, hG, hDe, hres, hxF, hκ, hκ0⟩ := hGrp hFun hInd hHyN hBC hCL X.P M.up z.up s x hx' hη (W ⊓ s.H1)
    (hW.inter s.sen.1)
  have b : s.BaseProperties G := hBp hFun hInd X.P M.up z.up s G hG hDe
  have hA := hOna X.P M.up z.up s G b ho
  have hall : ∀ u, u ∈ M.up.V := fun u => (M.hV u).2 (hV ▸ trivial)
  obtain ⟨α, β, y, hM, hCs, c0, hc0⟩ := exists_one_cusp_markSys hn M.up.V (eq_top_iff.mpr fun u _ => hall u) X.P.hyp.2.1
  obtain ⟨Bz, hD1, ⟨a, la, η, ha, hla, hηd, hD2⟩, hpr⟩ := hDual hDA hDu hBC hFun hCL hC1 hCu hDth X M z s G b ho _ α β y
    hM hCs
  obtain ⟨-, -, -, -, hR, -⟩ := (hCu X M).2 _ 1 α β y hM hCs
  have hy0 : M.up.ab (y 0) = 0 := M.up.cap.2 _ (hR 0)
  have hcT := cusp_vector_eigP_zero_atEveryPrime s ho hJet b.p3 hall hy0 (hc0 ▸ hat c0)
  have hrs : ∀ r, restrictYZero (s.iwasawaToPlane (M.D (y 0) r)) = PowerSeries.map s.φ (onZ z.G.io z.β (M.D (y 0) r)) := fun r =>
    (ho.2.2.1 _).trans (onS_eq_map_phi_atEveryPrime s _)
  obtain ⟨hbot, hHol, hCv⟩ := cusp_space_eq_span_cusp_vector_atEveryPrime hC1 hCu z hM hCs (th_eq_self_of_eigP_zero s.φ (map_res0_T_eq_map_phi_atEveryPrime s ho) hrs hcT) hne
  obtain ⟨hidem, hlg⟩ := hLg hLeaf X.P M.up z.up s G b ho
  obtain ⟨L, hL⟩ := hLft hJet X.P M.up z.up s (fun y hy φ hφ => weight_one_form_vanishes_one_cusp_atEveryPrime M hn hV hfull y hy φ hφ)
  have hsig := exists_eigBasis_and_isEig_zero_atEveryPrime s ho hBC hCL
  let D : PDcAtEveryPrime p M.h M.FreeModuleRank :=
    { toPBAtEveryPrime := s.pb G b
      T := s.T
      δ := s.δ
      U := fun σ : G => (s.U (s.O.res (σ : s.Γ))).map s.iwasawaToPlane
      x := s.φ x
      κ := fun σ : G => κ (σ : s.Γ)
      Bm := Bz.map s.iwasawaToPlane
      nrm := hNorm X.P M.up z.up s G b
      T_A := fun n i j => (hA n).1 _ fun r hr => s.sen.2.2.1 r hr i j
      idem := hidem
      dTh := dP_theta_eq_euler_dP_atEveryPrime s ho hJet hDth
      U_A := fun (σ : G) n i j => (hA n).2 _
      U_one := by
        show (s.U (s.O.res 1)).map s.iwasawaToPlane = 1
        rw [map_one]
        exact map_U_one_atEveryPrime s ho
      U_mul := fun (σ τ : G) => map_U_res_mul_cocycle_atEveryPrime s ho σ τ (s.sen.2.1 (hres σ σ.2).2) (s.sen.2.1 (hres τ τ.2).2)
      U_T := fun σ : G => map_U_mul_map_T_atEveryPrime s ho σ (hres σ σ.2).2
      U_d := fun (σ : G) v => dP_U_mulVec_eq_a2_dP_atEveryPrime s ho hUd σ v
      x_F := hxF
      κ_β := fun σ : G => hκ σ σ.2
      Trivial_on_De := fun (σ : G) hσ => ⟨by
        show (s.U (s.O.res (σ : s.Γ))).map s.iwasawaToPlane = 1
        rw [(b.Chi_act_trivial_on_De σ hσ).2.2]
        exact map_U_one_atEveryPrime s ho, hκ0 σ hσ⟩
      jets := hjets G hG b fun σ hσ => (hres σ hσ).1
      eb := hsig.1
      w0 := hsig.2
      B_A := fun n i j => (hA n).2 _
      D1 := hD1
      cu := fun r => s.iwasawaToPlane (M.D (y 0) r)
      cuspVectorBounded := fun n r => (hA n).2 _
      cuspVectorClosed := dP_cusp_vector_eq_zero_atEveryPrime s ho (hall _) hy0
      cusp_eigen_or_tower := hcT
      x_ne := fun ⟨a, h⟩ => hne ⟨a, s.φ.injective (by rw [h, zero_add, zero_add]; exact beta_eq_phi_beta_atEveryPrime s a)⟩
      D2 := ⟨a, fun r => s.iwasawaToPlane (la r), fun k r => s.iwasawaToPlane (η k r), ha, fun n r => ((hA n).2 _).1, hla,
        fun n k r => (hA n).2 _, hηd, hD2⟩
      pairing_nondegenerate := fun w hw => (hpr x hbot w hw).1
      pairing_symm := fun w hw w' hw' => ((hpr x hbot w hw).2 w' hw').1
      kernelPairCondition := fun w hw w' hw' => ((hpr x hbot w hw).2 w' hw').2
      lft := ⟨L.map s.G.io, fun i j => b.io_mem_field _, by
        have h := congrArg (fun A => A.map s.G.io) hL
        simp only [Matrix.map_mul] at h
        have e : (M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p]))).map s.G.io =
            s.T.map (fun f => co f 0 0) := by
          ext i j
          exact (ho.2.2.2.2.2.2.2.2 _).symm
        rw [e] at h
        exact h⟩
      lg := hlg (s.φ x) }
  refine ⟨D, s.φ, s.φ_norm, beta_eq_phi_beta_atEveryPrime s, map_res0_T_eq_map_phi_atEveryPrime s ho, fun _ => rfl, rfl, hbot, _, hrs, hHol,
    fun r => s.φ.injective ?_, hCv⟩
  have h := congrArg (PowerSeries.coeff 0) (hrs r)
  rw [twoVarSeries_coeff_restrictYZero, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  refine (h.symm.trans ((ho.2.2.2.2.2.2.2.2 _).trans ?_)).trans (map_zero s.φ).symm
  rw [MvPowerSeries.constantCoeff_map, constantCoeff_cusp_vector_eq_zero_atEveryPrime s hM.2.2.1 r, map_zero, map_zero]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
