import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.EigensectionTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.EtaTransport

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

def tr_J_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (Ψ : AddChar M.B z.G.CC → Prop) (x : z.G.CC) :
    Submodule z.G.CC (Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) :=
  Submodule.span z.G.CC {w | w ∈ z.K x ∧ ∀ ψ, Ψ ψ → (fun r => val z.β ψ (w r)) ∈ z.Cv ψ}

section
variable (hCL : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
include hCL

theorem tr_K_hol_atEveryPrime {x : z.G.CC} {w} (hw : w ∈ z.K x) (r : Fin M.FreeModuleRank₂) : Hol z.β (w r) :=
  ((((hCL X M z).2.2.2.2.2.2.1 x).2.1 w).1 hw).1.1 r

theorem tr_J_mem_atEveryPrime {Ψ : AddChar M.B z.G.CC → Prop} (hΨ : ∀ ψ, Ψ ψ → Tors z.β ψ) (x : z.G.CC) (w) :
    w ∈ tr_J_atEveryPrime z Ψ x ↔ w ∈ z.K x ∧ ∀ ψ, Ψ ψ → (fun r => val z.β ψ (w r)) ∈ z.Cv ψ := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem w h => exact h
  | zero =>
    refine ⟨zero_mem _, fun ψ h => ?_⟩
    have := (tr_V_atEveryPrime z hCL (hΨ ψ h)).C 0
    rw [map_zero] at this
    simp only [Pi.zero_apply, this]
    exact zero_mem _
  | add v w _ _ hv hw =>
    refine ⟨add_mem hv.1 hw.1, fun ψ h => ?_⟩
    simp only [Pi.add_apply, (tr_V_atEveryPrime z hCL (hΨ ψ h)).add (tr_K_hol_atEveryPrime hCL z hv.1 _) (tr_K_hol_atEveryPrime hCL z hw.1 _)]
    exact add_mem (hv.2 ψ h) (hw.2 ψ h)
  | smul a w _ hw =>
    refine ⟨Submodule.smul_mem _ _ hw.1, fun ψ h => ?_⟩
    simp only [Pi.smul_apply, PowerSeries.smul_eq_C_mul, (tr_V_atEveryPrime z hCL (hΨ ψ h)).mul ((tr_H_atEveryPrime z hCL).C _)
      (tr_K_hol_atEveryPrime hCL z hw.1 _), (tr_V_atEveryPrime z hCL (hΨ ψ h)).C]
    exact Submodule.smul_mem _ a (hw.2 ψ h)

theorem J_inf_cusps_eq_atEveryPrime (hCu : CuspStatementAtEveryPrime p) {Ψ : AddChar M.B z.G.CC → Prop} (hΨ : ∀ ψ, Ψ ψ → Tors z.β ψ) (x : z.G.CC) :
    tr_J_atEveryPrime z Ψ x ⊓ z.C.restrictScalars z.G.CC = z.CuspSections₂ x :=
  le_antisymm (fun w h => ⟨((tr_J_mem_atEveryPrime hCL z hΨ x w).1 h.1).1, h.2⟩) fun w h =>
    ⟨Submodule.subset_span ⟨h.1, fun ψ hψ => (tr_pt_atEveryPrime z hCL hCu).2.2.2 ψ (hΨ ψ hψ) w h.2 (tr_K_hol_atEveryPrime hCL z h.1)⟩, h.2⟩

theorem kerY_eq_J_one_atEveryPrime (x : z.G.CC) : z.CuspValuedAtZeroSections x = tr_J_atEveryPrime z (· = 1) x := by
  refine congrArg _ (Set.ext fun w => and_congr_right fun hw => ?_)
  simp only [forall_eq, tr_val_one_atEveryPrime z hCL (tr_K_hol_atEveryPrime hCL z hw _)]

theorem tr_K_atEveryPrime (x : z.G.CC) : z.K x = tr_J_atEveryPrime z (fun _ => False) x := by
  ext w
  rw [tr_J_mem_atEveryPrime hCL z (fun _ h => h.elim)]
  simp

end

section
variable (hEx : ClosedGroupDataExist₂AtEveryPrime p) (hCL : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hGr : ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatementAtEveryPrime p)
include hEx hCL hCu hGr

theorem tr_J_dim_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
    {Ψ : AddChar M.B z.G.CC → Prop} {Ψ1 : AddChar M1.B z1.G.CC → Prop} (hΨ : ∀ ψ, Ψ ψ → Tors z.β ψ)
    (hΨ1 : ∀ ψ, Ψ1 ψ → Tors z1.β ψ) (hc : ∀ ψ ψ1, (∀ a, ψ1 (t.y.q a) = t.γ (ψ a)) → (Ψ ψ ↔ Ψ1 ψ1)) (x : z.G.CC) :
    Module.finrank z1.G.CC (tr_J_atEveryPrime z1 Ψ1 (t.map x)) - Module.finrank z1.G.CC (z1.CuspSections₂ (t.map x)) =
      Module.finrank z.G.CC (tr_J_atEveryPrime z Ψ x) - Module.finrank z.G.CC (z.CuspSections₂ x) := by
  obtain ⟨Φ, Φ', i1, -, i3, i4, i5⟩ := tr_rel_atEveryPrime t hEx hCL hCu hGr
  have := ((hCL X M z).2.2.2.2.2.2.1 x).1
  have := ((hCL X1 M1 z1).2.2.2.2.2.2.1 (t.map x)).1
  have := Submodule.finiteDimensional_of_le fun w h => ((tr_J_mem_atEveryPrime hCL z hΨ x w).1 h).1
  have := Submodule.finiteDimensional_of_le fun w h => ((tr_J_mem_atEveryPrime hCL z1 hΨ1 (t.map x) w).1 h).1
  rw [← J_inf_cusps_eq_atEveryPrime hCL z hCu hΨ, ← J_inf_cusps_eq_atEveryPrime hCL z1 hCu hΨ1]
  refine tr_dim t.γ (tr_S_atEveryPrime t Φ).toAddMonoidHom (TransportRankOne.Tra.semilinearSectionMap_smul _ _ _) _ _ _ _ i3 i4 (fun w hw => ?_) fun w1 hw => ?_
  · obtain ⟨h1, h2⟩ := (tr_J_mem_atEveryPrime hCL z hΨ x w).1 hw
    obtain ⟨w1, h3, h4⟩ := (i5 x).1 w h1
    refine ⟨w1, Submodule.subset_span ⟨h3, fun ψ1 h5 => ?_⟩, h4⟩
    let ψ : AddChar M.B z.G.CC :=
      (t.γ.symm : z1.G.CC →* z.G.CC).compAddChar (ψ1.compAddMonoidHom t.y.q.toLinearMap.toAddMonoidHom)
    have e : ∀ a, ψ1 (t.y.q a) = t.γ (ψ a) := fun a => (t.γ.apply_symm_apply _).symm
    have h6 := (hc ψ ψ1 e).2 h5
    exact (tr_val_atEveryPrime t hCL hCu i1 (hΨ ψ h6) (hΨ1 ψ1 h5) e (tr_K_hol_atEveryPrime hCL z h1) (tr_K_hol_atEveryPrime hCL z1 h3) h4).1 (h2 ψ h6)
  · obtain ⟨h1, h2⟩ := (tr_J_mem_atEveryPrime hCL z1 hΨ1 _ w1).1 hw
    obtain ⟨w, h3, h4⟩ := (i5 x).2 w1 h1
    refine ⟨w, Submodule.subset_span ⟨h3, fun ψ h5 => ?_⟩, h4⟩
    let ψ1 : AddChar M1.B z1.G.CC :=
      (t.γ : z.G.CC →* z1.G.CC).compAddChar (ψ.compAddMonoidHom t.y.q.symm.toLinearMap.toAddMonoidHom)
    have e : ∀ a, ψ1 (t.y.q a) = t.γ (ψ a) := fun a => congrArg (fun b => t.γ (ψ b)) (t.y.q.symm_apply_apply a)
    have h6 := (hc ψ ψ1 e).1 h5
    exact (tr_val_atEveryPrime t hCL hCu i1 (hΨ ψ h5) (hΨ1 ψ1 h6) e (tr_K_hol_atEveryPrime hCL z h3) (tr_K_hol_atEveryPrime hCL z1 h1) h4).2 (h2 ψ1 h6)

theorem transportPreservesMultiplicity_holds₄_atEveryPrime : TransportPreservesMultiplicityAtEveryPrime p := fun X X1 M M1 z z1 t x => by
  refine ⟨?_, tr_eta_atEveryPrime hCL X X1 M M1 z z1 t x⟩
  have := tr_J_dim_atEveryPrime hEx hCL hCu hGr t (Ψ := fun _ => False) (Ψ1 := fun _ => False) (fun _ h => h.elim)
    (fun _ h => h.elim) (fun _ _ _ => Iff.rfl) x
  rwa [← tr_K_atEveryPrime hCL, ← tr_K_atEveryPrime hCL] at this

theorem transportMatrixModCusps_holds₃_atEveryPrime : TransportMatrixModCuspsAtEveryPrime p := fun X X1 M M1 z z1 t => by
  have hp : ∀ (k : ℕ) (ψ : AddChar M.B z.G.CC) (ψ1 : AddChar M1.B z1.G.CC), (∀ a, ψ1 (t.y.q a) = t.γ (ψ a)) →
      ((∀ a, ψ a ^ k = 1) ↔ ∀ a, ψ1 a ^ k = 1) := fun k ψ ψ1 e => by
    rw [t.y.q.surjective.forall]
    simp only [e, ← map_pow, map_eq_one_iff t.γ t.γ.injective]
  refine ⟨fun x => ⟨?_, fun k => tr_J_dim_atEveryPrime hEx hCL hCu hGr t (fun ψ h => tr_tors_atEveryPrime hCL z ⟨k, h⟩)
    (fun ψ h => tr_tors_atEveryPrime hCL z1 ⟨k, h⟩) (hp _) x⟩, ?_⟩
  · have := tr_J_dim_atEveryPrime hEx hCL hCu hGr t (Ψ := (· = 1)) (Ψ1 := (· = 1))
      (fun ψ h => tr_tors_atEveryPrime hCL z ⟨0, by simp [h]⟩) (fun ψ h => tr_tors_atEveryPrime hCL z1 ⟨0, by simp [h]⟩)
      (fun ψ ψ1 e => by simpa only [pow_one, DFunLike.ext_iff, AddChar.one_apply] using hp 1 ψ ψ1 e) x
    rwa [← kerY_eq_J_one_atEveryPrime hCL, ← kerY_eq_J_one_atEveryPrime hCL] at this
  · obtain ⟨Φ, Φ', -, i2, i3, -, i5⟩ := tr_rel_atEveryPrime t hEx hCL hCu hGr
    refine ⟨Φ, tr_S_atEveryPrime t Φ, i2, fun w => by rw [← tr_k_eq]; rfl, fun x => ⟨fun w hw => ?_, (i5 x).2⟩⟩
    obtain ⟨w1, h1, h2⟩ := (i5 x).1 w hw
    exact ⟨w1, h1, h2, fun h => ⟨hw, (i3 w).1 ((Submodule.sub_mem_iff_left _ h.2).1 h2)⟩,
      fun h => ⟨h1, (Submodule.sub_mem_iff_right _ ((i3 w).2 h.2)).1 h2⟩⟩

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
