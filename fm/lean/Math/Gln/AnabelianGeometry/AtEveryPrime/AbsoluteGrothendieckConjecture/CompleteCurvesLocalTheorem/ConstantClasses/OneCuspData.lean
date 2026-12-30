import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.ClassZeroCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.PlaneCuspVector
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.EigensectionBaseChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.PlaneCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.ConstantClassGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.SpectralNorm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.CharacterDiscRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.PlaneRestrictionAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.BaseExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (Eqv Tors Hol val es onZ dd ThetaConnection)
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Top
open AbsoluteGrothendieck.ConstantClassPlane.Top (mapSeriesVector)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def ConstantClassHypotheses₂AtEveryPrime : Prop := ClassesOfPointAtEveryPrime p ∧ CuspStatementAtEveryPrime p ∧ EigensectionDictionaryAtEveryPrime p ∧ ClosedSurfaceClasses.Up.L0.MarkedGroupDataExist₂AtEveryPrime p ∧ ClosedSurfaceClasses.Up.L0.ClassesOfPointAtEveryPrime p ∧
  ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatementAtEveryPrime p ∧ ClosedSurfaceClasses.Up.ConstantClassPlane.PlaneSplittingModCuspVectorAtEveryPrime p ∧ Form_Cut_atEveryPrime p ∧ CuspVectorLinearTermPairingAtEveryPrime p ∧ Org_Cut_atEveryPrime p ∧ Jets_Cut_atEveryPrime p

theorem exists_oneCusp_data_Kx_eq_span_atEveryPrime (H : ConstantClassHypotheses₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) {g : ℕ} {α β : Fin g → M.up.V}
    {y : Fin 1 → M.up.V} (hM : IsMarkedOneCuspModuleAtEveryPrime M g α β y) (hx : z.Cl x) (hη : z.eta x = 0) (hne : ¬ Eqv z.β 0 x) :
    ∃ (D : ConstantClassModuloVectorDataAtEveryPrime p M.h M.FreeModuleRank₂) (φ : z.G.CC →+* D.K) (c : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC), (∀ a, ‖φ a‖ = ‖a‖) ∧
      (D.β = fun a => φ (z.β a)) ∧ D.cu0 = mapSeriesVector φ c ∧ z.CuspSections₂ x = ⊥ ∧ (∀ r, Hol z.β (c r)) ∧
      z.C = Submodule.span (PowerSeries z.G.CC) {c} ∧
      (∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ → z.Cv ψ = Submodule.span z.G.CC {fun r => val z.β ψ (c r)}) ∧
      D.Kx = Submodule.span D.K (mapSeriesVector φ '' ((z.K x).map ((wedgeFixedVectorMap c).restrictScalars z.G.CC) :
        Set (Fin (M.FreeModuleRank₂ * M.FreeModuleRank₂) → PowerSeries z.G.CC))) := by
  classical
  obtain ⟨hC1, hCu, hDi, hEx, hCL, hGr, hLg, hForm, hOm, hOrg, hJets⟩ := H
  have hFun := W71.discFunctionProperties_holds₃ p
  have hInd := W71.functionsDirectSumDecomposition_holds p
  have hBp := Up.ConstantClassPlane.baseOverPointProperties_holds_atEveryPrime p
  have hOnp := Up.ConstantClassPlane.Onp.op_main_atEveryPrime p
  have hOna : Up.ConstantClassPlane.Ona_Cut_atEveryPrime p := Up.ConstantClassPlane.Ona.character_disc_functions_restrict_to_levels_atEveryPrime
  have hGrp := Up.ConstantClassPlane.Grp.gr_of_atEveryPrime p (Up.ConstantClassPlane.Tf.tateBoundNoTwistedInvariants_holds_atEveryPrime p) hBp hOnp hOna
  have hNorm := Up.ConstantClassPlane.Norm.spectral_norm_on_plane_atEveryPrime p
  have hx' : z.up.RepresentsMarkedClass₂ x := lt_of_lt_of_le hx (Nat.sub_le _ _)
  obtain ⟨s⟩ := Up.ConstantClassPlane.BaseExistence₂.baseOverPointExists_holds_atEveryPrime p hEx (W71.gaussFieldIsometricEmbeddings_holds₂ p) (W71.leafBaseOverGaussField_holds₂_atEveryPrime p) X.P M.up z.up
  have ho : s.OnP := hOnp X.P M.up z.up s ⊤ (hBp hFun hInd X.P M.up z.up s ⊤ isOpen_univ le_top)
  obtain ⟨W, la, lg1, hW, hla, hl, hjets⟩ := hJets X M z s ho g α β y hM
  obtain ⟨G, κ, hG, hDe, hres, hxF, hκ, hκ0⟩ := hGrp hFun hInd (W71.etaEmbeddingNaturality_holds p) (W71.eigenbasisBaseChange_holds p) hCL X.P M.up z.up s x
    hx' hη (W ⊓ s.H1) (hW.inter s.sen.1)
  have b : s.IsPlaneBase G := hBp hFun hInd X.P M.up z.up s G hG hDe
  obtain ⟨hfix, hlg1, hjet⟩ := hjets G hG b fun σ hσ => (hres σ hσ).1
  have hA := hOna X.P M.up z.up s G b ho
  obtain ⟨Bz, hD1, hD2⟩ := hForm X M z s G b ho g α β y hM
  obtain ⟨⟨S, nn, hcu, hn0, hind, halt⟩, hγ, h12⟩ := hOm X M z s G b ho g α β y hM
  obtain ⟨hidem, hlft, hcT, hdT, hUc⟩ := hOrg X M z s G b ho g α β y hM _ _ rfl rfl
  obtain ⟨c, hc⟩ : ∃ c : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC, c = fun r => onZ z.G.io z.β (M.D (y 0) r) := ⟨_, rfl⟩
  have hrs : ∀ r, restrictYZero (cuPAtEveryPrime s (y 0) r) = PowerSeries.map s.φ (c r) := fun r =>
    hc ▸ (ho.2.2.1 _).trans (line_restriction_eq_map_atEveryPrime s _)
  obtain ⟨hbot, hHol, hCC, hCv, hK⟩ := exists_cusp_line_eigL_atEveryPrime hC1 hCu hGr hDi z hM hc (th_eq_self_of_eigP_zero₂ s.φ (senMatrix_map_res_zero_atEveryPrime s ho) hrs fun i => by
    rw [hcT, map_zero, zero_mul, add_zero, one_mul]) hne
  obtain ⟨xs, ws, i0, he, -, hd0, hd1⟩ := (hC1 X M z).1
  obtain ⟨-, A2, -, -, hA2⟩ := he.1.2.2.2
  have hβ : s.β = fun a => s.φ (z.β a) := funext (base_beta_eq_map_beta_atEveryPrime s)
  have hT0 : s.CorrectedPlaneSenMatrix.map restrictYZero = z.T0.map (PowerSeries.map s.φ) := Tc_map_res0_atEveryPrime s hl ho
  obtain ⟨N, e, he0, hei, hes⟩ := exists_wedge_relation_baseChange s.φ z.β M.δ (mapSeriesVector s.φ c) hA2 hd0 hd1
  have hw : ∀ j, IsHolomorphicEigencycleModulo z.β z.T0 M.δ c (xs (e j)) (ws (e j)) := fun j =>
    hK _ _ (Submodule.subset_span ⟨he.1.2.2.1 _, hd1 _ (he0 j)⟩)
  have hc0 : (fun r => restrictYZero (cuPAtEveryPrime s (y 0) r)) = mapSeriesVector s.φ c := funext hrs
  obtain ⟨CE, n0, XX, hX1, hX2, hlg⟩ := hLg X.P M.up z.up s G b ho g α β y _ hM.mark hM.cusp rfl hcT hγ (s.φ x)
  have hdc : ∀ v : Fin M.FreeModuleRank₂ → IteratedPowerSeries s.G.CC, dP s.β s.γ s.δ v = 0 → dP s.β s.γ s.δ (ThP s.CorrectedPlaneSenMatrix v) = 0 := fun v hv => by
    rw [ThP_Tc_eq_ThP_add_smul_atEveryPrime s hl, dP_add, hdT, hv, mul_zero, add_zero]
    simp [PlaneEulerOperator]
  have hcc : ThP s.CorrectedPlaneSenMatrix (cuPAtEveryPrime s (y 0)) = (1 + kC la * PowerSeries.C PowerSeries.X : IteratedPowerSeries s.G.CC) • cuPAtEveryPrime s (y 0) := by
    rw [ThP_Tc_eq_ThP_add_smul_atEveryPrime s hl, hcT, add_smul, one_smul]
  let D : ConstantClassModuloVectorDataAtEveryPrime p M.h M.FreeModuleRank₂ :=
    { toPBAtEveryPrime := s.pb G b
      T := s.CorrectedPlaneSenMatrix
      δ := s.δ
      U := fun σ : G => (s.U (s.O.res (σ : s.Γ))).map s.iwasawaToPlane
      x := s.φ x
      κ := fun σ : G => κ (σ : s.Γ)
      Bm := Bz.map s.iwasawaToPlane
      cu := cuPAtEveryPrime s (y 0)
      lam := la
      lg1 := fun σ : G => lg1 σ
      Z := planeKoszulCombinationsAtEveryPrime s
      S := S
      nn := nn
      nrm := hNorm X.P M.up z.up s G b
      T_A := fun n => Tc_entry_A_of_T_entry_A_atEveryPrime s hl G b n hla fun i j => (hA n).1 _ fun r hr => s.sen.2.2.1 r hr i j
      idem := hidem
      dTh := hdc
      U_A := fun (σ : G) n i j => (hA n).2 _
      U_one := by
        show (s.U (s.O.res 1)).map s.iwasawaToPlane = 1
        rw [map_one]
        exact cocycle_map_iwasawaToPlane_one_atEveryPrime s ho
      U_mul := fun (σ τ : G) => cocycle_map_iwasawaToPlane_mul_atEveryPrime s ho σ τ (s.sen.2.1 (hres σ σ.2).2) (s.sen.2.1 (hres τ τ.2).2)
      U_T := fun σ : G => U_mul_Tc_map_eq_atEveryPrime s hl ho σ (hres σ σ.2).2 (hfix σ σ.2)
      U_d := fun (σ : G) v => differential_cocycle_mulVec_action_atEveryPrime s ho (planeCuspVector_Ud_holds_atEveryPrime p) σ v
      MulVec_cusp_eq_smul := fun σ : G => hUc σ
      x_F := hxF
      κ_β := fun σ : G => hκ σ σ.2
      Trivial_on_De := fun (σ : G) hσ => ⟨by
        show (s.U (s.O.res (σ : s.Γ))).map s.iwasawaToPlane = 1
        rw [(b.Chi_act_trivial_on_De σ hσ).2.2]
        exact cocycle_map_iwasawaToPlane_one_atEveryPrime s ho, hκ0 σ hσ⟩
      lg1_mul := fun σ τ : G => hlg1 σ σ.2 τ τ.2
      jets := hjet
      classVectorEqSum := hcu
      nn_0 := hn0
      omegaLinearIndependent := hind
      form_alternating := halt
      h_pos := by show 0 < M.d + 1 + M.e; omega
      classVectorDerivEqZero := dP_iwasawaToPlane_D_eq_zero_atEveryPrime s ho (y 0).2 (M.up.cap.2 _ hM.rad)
      cusp_eigen_or_tower := hcc
      lam_F := hla
      eb := by
        show ∃ (N : ℕ) (xs : Fin N → s.G.CC) (ws : Fin N → Fin M.FreeModuleRank₂ → PowerSeries s.G.CC),
          (∀ i, IsHolomorphicEigencycleModulo s.β (s.CorrectedPlaneSenMatrix.map restrictYZero) s.δ (fun r => restrictYZero (cuPAtEveryPrime s (y 0) r)) (xs i) (ws i)) ∧
          LinearIndependent (PowerSeries s.G.CC) (fun i => wg (fun r => restrictYZero (cuPAtEveryPrime s (y 0) r)) (ws i)) ∧
          ∀ v : Fin M.FreeModuleRank₂ → PowerSeries s.G.CC, dd s.β s.δ v = 0 →
            ∃ (c : PowerSeries s.G.CC) (f : Fin N → PowerSeries s.G.CC), c ≠ 0 ∧
              wg (fun r => restrictYZero (cuPAtEveryPrime s (y 0) r)) (c • v - ∑ i, f i • ws i) = 0
        rw [hc0, hT0, hβ]
        exact ⟨N, _, _, fun j => eigL_map s.φ z.β M.δ s.φ_norm (hw j), hei, hes⟩
      B_A := fun n i j => (hA n).2 _
      D0 := fun v v' hv hv' => (hD1 v v' hv hv').1
      D1 := fun v v' hv hv' => (hD1 v v' hv hv').2
      Z_A := fun η hη => ⟨Z_d_atEveryPrime s ho hη, fun n r => by
        obtain ⟨a, rfl⟩ := hη
        exact (hA n).2 _⟩
      Z_kos := planeKoszulCycle_mem_planeKoszulCombinations_atEveryPrime s ho
      δ_ne := by
        by_contra h0
        push Not at h0
        have h1 : ∀ r, z.β (M.δ r) = 0 := fun r => by
          rw [show M.δ r = 0 from h0 r]; simp [PtAtEveryPrime.β, AbsoluteGrothendieck.L0.form]
        exact PowerSeries.X_ne_zero (hd0.symm.trans (by simp [dd, h1, AbsoluteGrothendieck.L0.expSeries_zero₅]))
      D2 := fun q => (hD2 q).elim fun a ha => ⟨_, ⟨a, rfl⟩, ha⟩
      lft := hlft
      a12 := h12
      lg := ⟨max CE 0, n0, XX, hX1, hX2, fun n hn => by
        obtain ⟨N, w, xs, h1, h2⟩ := hlg n hn
        refine ⟨N, w, xs, h1, fun η hη => ?_⟩
        obtain ⟨a, rfl⟩ := exists_eq_sum_of_mem_planeKoszulCombinations_atEveryPrime s ho hη
        refine exists_cycle_combination_wedge_eq_zero_sp_le_atEveryPrime (s.pb G b) _ (fun q : Fin M.FreeModuleRank₂ × Fin M.FreeModuleRank₂ => planeKoszulCycleAtEveryPrime s q.1 q.2) w _ (by positivity)
          (fun r => (s.pb G b).levelRing_mono_subfield n le_top ((hA n).2 _).1) (fun j => (h1 j).2.1) (fun q => ?_) _
          fun q => ⟨(s.pb G b).levelRing_mono_subfield n le_top ((hA n).2 _).1, ((hA n).2 _).2⟩
        obtain ⟨f, h3, h4, h5⟩ := h2 q.1 q.2 _ (planeKoszulCycle_eq_iwasawaToPlane_koszul_atEveryPrime s ho q.1 q.2)
        exact ⟨f, h3, h4, fun q' => (h5 q').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩ }
  have hc1 : D.cu0 = mapSeriesVector s.φ c := hc0
  refine ⟨D, s.φ, c, s.φ_norm, hβ, hc1, hbot, hHol, hCC, hCv, Kx_eq_span_baseChange_image_atEveryPrime (K := z.G.CC) (β := z.β) D s.φ s.φ_norm hβ hT0 hc1
    rfl (z.K x) (hK x) hw (hc1 ▸ hei) (by rw [hc1, show D.β = _ from hβ]; exact hes) fun j hj =>
    Submodule.subset_span ⟨?_, ?_⟩⟩
  · exact ((he.2.2.2.2 x).2.1 _).mp ((he.2.2.2.2 x).1 ▸ Submodule.subset_span ⟨_, hj, rfl⟩)
  · have := hd1 _ (he0 j)
    simp only [dd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at this ⊢
    rw [this, mul_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
