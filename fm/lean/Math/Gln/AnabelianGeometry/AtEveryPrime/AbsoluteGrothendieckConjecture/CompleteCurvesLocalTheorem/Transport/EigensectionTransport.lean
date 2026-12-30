import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.EigensectionTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.SenOperatorOnCycles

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
open AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace (holomorphicClosureProperties₂ torsionValueProperties holomorphicSubring₂ torsionValueRingHom hol_mulVec_of_closure v_mv torsionValue_sub hol_sub_of_closure)

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)

theorem tr_Γ_hol_atEveryPrime {f : PowerSeries z.G.CC} (hf : Hol z.β f) : Hol z1.β (tr_Γ_atEveryPrime t f) :=
  hol_rescaleMap (t.γ : z.G.CC →+* z1.G.CC) _ z.β z1.β t.y.q.toEquiv t.γ_norm (tr_chi_norm_atEveryPrime t) (tr_beta_atEveryPrime t) hf

abbrev tr_Γ_atEveryPrime' : PowerSeries z1.G.CC →+* PowerSeries z.G.CC :=
  mapRescaleRingHom (t.γ.symm : z1.G.CC →+* z.G.CC) (t.γ.symm (z1.G.io (chi p t.y.σ))⁻¹)

theorem tr_Γ'_hol_atEveryPrime {f : PowerSeries z1.G.CC} (hf : Hol z1.β f) : Hol z.β (tr_Γ_atEveryPrime' t f) := by
  have hγ' : ∀ a, ‖t.γ.symm a‖ = ‖a‖ := fun a => by rw [← t.γ_norm, t.γ.apply_symm_apply]
  refine hol_rescaleMap _ _ z1.β z.β t.y.q.toEquiv.symm hγ' (by rw [hγ', norm_inv, tr_chi_norm_atEveryPrime, inv_one]) (fun b => ?_) hf
  have := tr_beta_atEveryPrime t (t.y.q.symm b)
  rw [t.y.q.apply_symm_apply] at this
  show z.β (t.y.q.symm b) = t.γ.symm _ * t.γ.symm (z1.β b)
  rw [← map_mul, this, inv_mul_cancel_left₀ (tr_chi_ne_atEveryPrime t), t.γ.symm_apply_apply]

abbrev tr_S_atEveryPrime (Φ : Matrix (Fin M1.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M1.h)) :=
  tr_G (tr_Γ_atEveryPrime t) (Φ.map (tr_k z1.G.io z1.β))

theorem tr_S_hol_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (Φ : Matrix (Fin M1.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M1.h))
    {w : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC} (hw : ∀ r, Hol z.β (w r)) (r : Fin M1.FreeModuleRank₂) : Hol z1.β (tr_S_atEveryPrime t Φ w r) :=
  hol_mulVec_of_closure (tr_H_atEveryPrime z1 hCL) (fun _ _ => by rw [Matrix.map_apply, tr_k_eq]; exact tr_hol_atEveryPrime z1 hCL _)
    (fun i => tr_Γ_hol_atEveryPrime t (hw i)) r

theorem tr_gr_atEveryPrime (hGr : ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatementAtEveryPrime p) (z : PtAtEveryPrime M) {w : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC} (hw : dd z.β M.δ w = 0) :
    tr_Th z.T w - tr_Th z.T0 w ∈ z.C := by
  have h := (hGr X.P M.up M.up z.up LinearMap.id z.β le_rfl (fun _ _ => rfl) rfl).1.2.2.1 w
    ((dotProduct_comm _ _).trans hw)
  have e : tr_Th z.T w - tr_Th z.T0 w = z.T *ᵥ w - z.T0 *ᵥ w :=
    funext fun i => add_sub_add_left_eq_sub _ _ _
  rw [e]
  exact h

theorem tr_rel_atEveryPrime (hEx : ClosedGroupDataExist₂AtEveryPrime p) (hCL : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hGr : ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatementAtEveryPrime p) :
    ∃ (Φ : Matrix (Fin M1.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M1.h)) (Φ' : Matrix (Fin M.FreeModuleRank₂) (Fin M1.FreeModuleRank₂) (padicIntMvPowerSeries p M1.h)),
      tr_Inv (binomialSubstRingHom (latticeMapMatrix₂ p t.y.q)) (ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x : Set X.P.F) M.D (ClosedSurfaceGroupGalois.Up.L0.Rad X1.P.x : Set X1.P.F) M1.D Φ Φ' ∧
      (∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X1.pr v1 = t.y.φ (X.pr v) →
        M1.D v1 - Φ *ᵥ (fun r => psh p (latticeMapMatrix₂ p t.y.q) (M.D v r)) ∈ M1.C) ∧
      (∀ w, tr_S_atEveryPrime t Φ w ∈ z1.C ↔ w ∈ z.C) ∧ (∀ w1, ∃ w, tr_S_atEveryPrime t Φ w - w1 ∈ z1.C) ∧
      ∀ x, (∀ w ∈ z.K x, ∃ w1 ∈ z1.K (t.map x), tr_S_atEveryPrime t Φ w - w1 ∈ z1.C) ∧
        ∀ w1 ∈ z1.K (t.map x), ∃ w ∈ z.K x, tr_S_atEveryPrime t Φ w - w1 ∈ z1.C := by
  obtain ⟨Φ, Φ', i1, i2, i3, i4, i5⟩ := tr_core_atEveryPrime hEx hCL hCu t
  have g1 : ∀ f, tr_Γ_atEveryPrime t (tr_Γ_atEveryPrime' t f) = f := rescaleMap_rescaleMap_symm t.γ (tr_chi_ne_atEveryPrime t)
  have inj : Function.Injective (tr_Γ_atEveryPrime t) := rescaleMap_injective _ _ (tr_chi_ne_atEveryPrime t)
  obtain ⟨b1, b2⟩ := tr_base i1 (tr_k z.G.io z.β) (tr_k z1.G.io z1.β) (tr_Γ_atEveryPrime t) (tr_Γ_atEveryPrime' t) g1 (fun a => inj (g1 _))
    (tr_k_psh_atEveryPrime t hCL) z.C z1.C (by rw [tr_k_eq]; rfl) (by rw [tr_k_eq]; rfl)
  refine ⟨Φ, Φ', i1, i2, b1, fun w1 => ⟨_, b2 w1⟩, fun x => ?_⟩
  obtain ⟨-, -, p1, -⟩ := tr_pt_atEveryPrime z hCL hCu
  obtain ⟨s1, -, p2, -⟩ := tr_pt_atEveryPrime z1 hCL hCu
  have hK := ((hCL X M z).2.2.2.2.2.2.1 x).2.1
  have hK1 := ((hCL X1 M1 z1).2.2.2.2.2.2.1 (t.map x)).2.1
  have hd : ∀ w, dd z.β M.δ w = 0 → dd z1.β M1.δ (tr_S_atEveryPrime t Φ w) = 0 := fun w h3 => by
    refine (sum_semilinear_mul_boundary (d := fun r => es (z.β (M.δ r)) - 1) _ _ (fun r => ?_) w).trans (by
      rw [show ∑ r, w r * _ = 0 from h3, map_zero])
    have := congrArg (tr_k z1.G.io z1.β) (i3 r)
    rw [tr_k_psh_atEveryPrime t hCL, tr_k_th_atEveryPrime hCL, map_sum] at this
    simpa only [map_mul, tr_k_th_atEveryPrime hCL, Matrix.map_apply] using this
  have key : ∀ w, dd z.β M.δ w = 0 → tr_Th z1.T (tr_S_atEveryPrime t Φ w) -
      (1 + PowerSeries.C (t.map x) * PowerSeries.X : PowerSeries z1.G.CC) • tr_S_atEveryPrime t Φ w -
      tr_S_atEveryPrime t Φ (tr_Th z.T w - (1 + PowerSeries.C x * PowerSeries.X : PowerSeries z.G.CC) • w) ∈ z1.C := fun w hw => by
    convert z1.C.sub_mem (z1.C.add_mem (i5 w hw) (tr_gr_atEveryPrime hGr z1 (hd w hw))) ((b1 _).2 (tr_gr_atEveryPrime hGr z hw)) using 1
    rw [map_sub, map_sub, LinearMap.map_smulₛₗ, map_add, map_one, map_mul, rescaleMap_C, rescaleMap_X, ClosedSurfaceClasses.L0.TrAtEveryPrime.map, map_add t.γ,
      RingHom.coe_coe]
    simp only [map_mul, map_add]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun w hw => ?_, fun w1 hw1 => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := (hK w).1 hw
    refine p2 _ _ (tr_S_hol_atEveryPrime t hCL Φ h1) (hd w h3) ?_
    have := key w h3
    rwa [show tr_Th z.T w = (1 + PowerSeries.C x * PowerSeries.X : PowerSeries z.G.CC) • w from funext h2,
      sub_self, map_zero, sub_zero] at this
  · obtain ⟨⟨h1, h2⟩, h3⟩ := (hK1 w1).1 hw1
    have b3 := b2 w1
    generalize hw : (fun r => tr_Γ_atEveryPrime' t ((Φ'.map (tr_k z1.G.io z1.β) *ᵥ w1) r)) = w at b3
    have c1 : ∀ r, Hol z.β (w r) := fun r => by
      rw [← hw]
      exact tr_Γ'_hol_atEveryPrime t (hol_mulVec_of_closure (tr_H_atEveryPrime z1 hCL)
        (fun _ _ => by rw [Matrix.map_apply, tr_k_eq]; exact tr_hol_atEveryPrime z1 hCL _) h1 r)
    have c2 : dd z.β M.δ w = 0 := inj (by
      rw [← hw, map_zero, dd, map_sum]
      simp only [map_mul, g1]
      refine (sum_semilinear_mul_boundary (RingHom.id _) (Φ'.map (tr_k z1.G.io z1.β)) (d := fun r => es (z1.β (M1.δ r)) - 1)
        (fun r => ?_) w1).trans h3
      have := congrArg (tr_k z1.G.io z1.β) (i4 r)
      rw [tr_k_th_atEveryPrime hCL, map_sum] at this
      simpa only [map_mul, tr_k_psh_atEveryPrime t hCL, tr_k_th_atEveryPrime hCL, Matrix.map_apply, RingHom.id_apply] using this)
    have c3 := z1.C.sub_mem (tr_St_mem s1 b3)
      (z1.C.smul_mem (1 + PowerSeries.C (t.map x) * PowerSeries.X : PowerSeries z1.G.CC) b3)
    rw [map_sub, show tr_Th z1.T w1 = (1 + PowerSeries.C (t.map x) * PowerSeries.X : PowerSeries z1.G.CC) • w1
      from funext h2, smul_sub, sub_sub_sub_cancel_right] at c3
    have c4 := z1.C.sub_mem c3 (key w c2)
    rw [sub_sub_cancel] at c4
    obtain ⟨v0, d1, d2⟩ := p1 x w c1 c2 ((b1 _).1 c4)
    refine ⟨v0, d1, ?_⟩
    have := z1.C.sub_mem b3 ((b1 _).2 d2)
    rwa [map_sub, sub_sub_sub_cancel_left] at this

def tr_ev_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {ψ : AddChar M.B z.G.CC} (h : Tors z.β ψ) : padicIntMvPowerSeries p M.h →+* z.G.CC :=
  (torsionValueRingHom (tr_H_atEveryPrime z hCL) (tr_V_atEveryPrime z hCL h)).comp ((tr_k z.G.io z.β).codRestrict (holomorphicSubring₂ (tr_H_atEveryPrime z hCL)) fun f => by
    rw [tr_k_eq]; exact tr_hol_atEveryPrime z hCL f)

theorem tr_val_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) {Φ : Matrix (Fin M1.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M1.h)} {Φ'}
    (i1 : tr_Inv (binomialSubstRingHom (latticeMapMatrix₂ p t.y.q)) (ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x : Set X.P.F) M.D (ClosedSurfaceGroupGalois.Up.L0.Rad X1.P.x : Set X1.P.F) M1.D Φ Φ')
    {ψ : AddChar M.B z.G.CC} {ψ1 : AddChar M1.B z1.G.CC} (h : Tors z.β ψ) (h1 : Tors z1.β ψ1)
    (hψ : ∀ a, ψ1 (t.y.q a) = t.γ (ψ a)) {w w1} (hw : ∀ r, Hol z.β (w r)) (hw1 : ∀ r, Hol z1.β (w1 r))
    (hS : tr_S_atEveryPrime t Φ w - w1 ∈ z1.C) :
    (fun r => val z.β ψ (w r)) ∈ z.Cv ψ ↔ (fun r => val z1.β ψ1 (w1 r)) ∈ z1.Cv ψ1 := by
  have hv : ∀ f, Hol z.β f → val z1.β ψ1 (tr_Γ_atEveryPrime t f) = t.γ (val z.β ψ f) := fun f hf =>
    valAt_transport_eq (t.γ : z.G.CC →+* z1.G.CC) _ t.y.q.toEquiv t.γ_norm (tr_chi_norm_atEveryPrime t) (tr_beta_atEveryPrime t) hψ hf
      (((W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (hCL X M z).2.2.1).2.1 ψ h).2.1 f hf)
      (((W71.discFunctionProperties_holds₃ p z1.G.CC z1.G.io M1.h z1.β z1.G.io_norm (hCL X1 M1 z1).2.2.1).2.1 ψ1 h1).2.1 _ (tr_Γ_hol_atEveryPrime t hf))
  obtain ⟨b1, -⟩ := tr_base i1 (tr_ev_atEveryPrime hCL z h) (tr_ev_atEveryPrime hCL z1 h1) (t.γ : z.G.CC →+* z1.G.CC)
    (t.γ.symm : z1.G.CC →+* z.G.CC) t.γ.apply_symm_apply t.γ.symm_apply_apply (fun f => by
      show val z1.β ψ1 (tr_k _ _ _) = t.γ (val z.β ψ (tr_k _ _ _))
      rw [tr_k_psh_atEveryPrime t hCL, hv _ (by rw [tr_k_eq]; exact tr_hol_atEveryPrime z hCL f)]) (z.Cv ψ) (z1.Cv ψ1)
    (by rw [ClosedSurfaceClasses.L0.PtAtEveryPrime.Cv, ← tr_k_eq]; rfl) (by rw [ClosedSurfaceClasses.L0.PtAtEveryPrime.Cv, ← tr_k_eq]; rfl)
  have hSh := tr_S_hol_atEveryPrime t hCL Φ hw
  have c1 := (tr_pt_atEveryPrime z1 hCL hCu).2.2.2 ψ1 h1 _ hS fun r => hol_sub_of_closure (tr_H_atEveryPrime z1 hCL) (hSh r) (hw1 r)
  have c2 : (fun r => val z1.β ψ1 ((tr_S_atEveryPrime t Φ w - w1) r)) = tr_G (t.γ : z.G.CC →+* z1.G.CC)
      (Φ.map (tr_ev_atEveryPrime hCL z1 h1)) (fun r => val z.β ψ (w r)) - fun r => val z1.β ψ1 (w1 r) := funext fun r => by
    rw [Pi.sub_apply, Pi.sub_apply, torsionValue_sub (tr_H_atEveryPrime z1 hCL) (tr_V_atEveryPrime z1 hCL h1) (hSh r) (hw1 r), tr_G_apply,
      v_mv (tr_H_atEveryPrime z1 hCL) (tr_V_atEveryPrime z1 hCL h1) (fun _ _ => by rw [Matrix.map_apply, tr_k_eq]; exact tr_hol_atEveryPrime z1 hCL _)
        (fun i => tr_Γ_hol_atEveryPrime t (hw i))]
    simp only [hv _ (hw _)]
    rfl
  rw [c2] at c1
  rw [← b1]
  exact ⟨fun a => (Submodule.sub_mem_iff_right _ a).1 c1, fun a => (Submodule.sub_mem_iff_left _ a).1 c1⟩

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
