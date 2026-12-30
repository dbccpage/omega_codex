import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Assembly.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.GenusStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.JetConditionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedQuotient.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietorisTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Sections.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Sections.CocycleTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Main

namespace AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem WcP_of_TP_of_weightSetSymmetric (J : ActionCondition₂ p) (hSym : UniformWeightSurfaceGroups.SymAuxiliaryStatement p) (hL : FullTowerIsCurveTower p) (hD : DemushkinAllQuotientsSurfaceGroups p) (hT : TheoremUnderCondition p J) :
    WcP p J := by
  intro H0 F _ _ _ _ _ _ ρ g a b s hH hJ
  have hNN : NoNeg p ρ := hT H0 F ρ g a b s hH hJ
  have hneg : ∀ k : ℤ, k < 0 → s k = 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨k, hk, hs⟩ := hc
    exact hs (hL H0 F ρ g a b s hH hNN (hD H0 F ρ g a b s hH hNN ⟨k, hk, hs⟩) k hk)
  obtain ⟨-, hsym, -⟩ := hSym H0 F ρ g a b s hH
  refine SenWeightsSurfaceGroups.Top.weights_zero_one_of_uniform p hH.1 hH.2.2.2 fun k h0 h1 => ?_
  rcases lt_or_gt_of_ne h0 with h | h
  · exact hneg k h
  · rw [hsym k]; exact hneg _ (by omega)

theorem cappingForCondition_of_passesToQuotients (J : ActionCondition₂ p) (hU : CappedGroupUniformWeights p) (hQ : ConditionPassesToQuotients p J) (hR : PassesToOpenSubgroups₂ p J) (hW : WcP p J) : CappingForCondition p J :=
  CapQ.cuspidalGroupWeights_of_closedGroupWeights p J (CapQ.cappedQuotientExists_holds p) hU hQ hR hW

theorem curveGroup_of_cappingForCondition (J : ActionCondition₂ p) (hC : CappingForCondition p J) : L1P p J := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hM hJ hE hc hn hN
  have hZ := cuspSupportOfNoStableClass_holds p H0 F ρ g n α β x hM (CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext hM hE hN)
  exact (CurveSurfaceGroup.localTheoremIff_holds p hM.1.1 G1 H0 F ρ1 ρ g n α β x c0 hM.1.2.2.1 hM.2.1 hE hc hn hN).1
    ⟨hM.1.2.2.2.2.2, hC H0 F ρ g n α β x hM hZ hJ⟩

theorem weight_equivalence_of_all_parts (hA : AllP p (cM p)) : IffW p (cM p) := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM c hc
  exact ⟨hA H0 F ρ g n α β x hM, fun hW => SenOperatorOnFunctions.Top.inertiaFrobeniusOutsideFiniteSet_holds p H0 F ρ g n α β x hM hW c hc⟩

theorem as_imp_all {J J' : ActionCondition₂ p} (h : ConditionImplies p J J') (hA : AllP p J') : AllP p J :=
  fun H0 F _ _ _ _ _ _ ρ g n α β x hM hJ =>
    hA H0 F ρ g n α β x hM (h H0 F ρ hM.1.2.1 hM.1.2.2.2.2.1 hJ)

theorem as_imp_t {J J' : ActionCondition₂ p} (h : ConditionImplies p J J') (hA : TheoremUnderCondition p J') : TheoremUnderCondition p J :=
  fun H0 F _ _ _ _ _ _ ρ g a b s hH hJ => hA H0 F ρ g a b s hH (h H0 F ρ hH.1.2.1 hH.1.2.2.2.2.1 hJ)

section
variable {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (h : H1 ≤ H0)

theorem as_res_act (hA : isJointlyContinuousAction p H0 F ρ) : isJointlyContinuousAction p H1 F (ρ.comp (Subgroup.inclusion h)) :=
  hA.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk fun q => h q.1.2).prodMk continuous_snd)

theorem as_res_gal (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hG : GalHyp p H0 F ρ) :
    GalHyp p H1 F (ρ.comp (Subgroup.inclusion h)) := by
  refine ⟨hG.1, hH1, hG.2.2.1, hG.2.2.2.1, as_res_act p ρ h hG.2.2.2.2.1, fun U hU => ?_⟩
  obtain ⟨H, h1, -, h3, h4⟩ := hG.2.2.2.2.2 U hU
  refine ⟨H ⊓ H1, by rw [Subgroup.coe_inf]; exact h1.inter hH1, inf_le_right,
    fun σ hσ => h3 ⟨σ, h σ.2⟩ hσ.1, fun φ hφ => ?_⟩
  obtain ⟨n, c, ψ, k, h5, h6⟩ := h4 φ hφ
  exact ⟨n, c, ψ, k, fun i => ⟨(h5 i).1, fun σ hσ => (h5 i).2 ⟨σ, h σ.2⟩ hσ.1⟩, h6⟩

theorem as_res_j (J : ActionCondition₂ p) (hQ : ConditionPassesToQuotients p J) (hR : PassesToOpenSubgroups₂ p J) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hA : isJointlyContinuousAction p H0 F ρ) (hJ : J H0 F ρ) : J H1 F (ρ.comp (Subgroup.inclusion h)) := by
  have hK : actionPreservesSubgroup p ρ H1 ⊤ := fun _ _ _ => Iff.rfl
  have : CompactSpace (⊤ : Subgroup F) := isCompact_iff_compactSpace.1 (by simpa using isCompact_univ)
  have he : ∀ (σ : H1) (v : (⊤ : Subgroup F)), ((GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictedActionHom p ⊤ ρ H1 h hK σ v : (⊤ : Subgroup F)) : F) =
    ρ ⟨σ, h σ.2⟩ v := fun _ _ => rfl
  exact hQ H1 _ _ F _ (⊤ : Subgroup F).subtype hH1 (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isAction_restrict_subgroup p (ρ := ρ) (h10 := h) _ he hA)
    continuous_subtype_val (fun z => ⟨⟨z, trivial⟩, rfl⟩) he
    (hR H0 F ρ ⊤ H1 h _ isOpen_univ hH1 hA he hJ)

def as_tw (f : H0 → F) (hf : ∀ σ τ, f (σ * τ) = f σ * ρ σ (f τ)) : H0 →* MulAut F :=
  MonoidHom.mk' (fun σ => MulAut.conj (f σ) * ρ σ) fun σ τ => MulEquiv.ext fun z => by
    simp [hf, mul_assoc]
end

theorem allMarked_of_cappingForCondition (J : ActionCondition₂ p) (hQ : ConditionPassesToQuotients p J) (hR : PassesToOpenSubgroups₂ p J) (hT : TwP p J) (hD : ConditionPassesToClosedSubgroups p J) (hC : CappingForCondition p J) :
    AllP p J := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hJ
  obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hG, -, hz, hv⟩ := ProPTreeDecomposition.Top.graphOfGroupsVertexTheorem_holds p H0 F ρ g n α β x hM
  refine SenWeightsSurfaceGroups.mayerVietorisWeights_holds p H0 F ρ g n α β x hM k r z D o t a a' gv nv α' β' y hG hz fun v => ?_
  obtain ⟨H1, h, f, ρ1, hTw, hM1, hZ1, -⟩ := hv v
  refine ⟨H1, h, f, ρ1, hTw, hM1, Or.inr ?_⟩
  have hDc := (hG.1 v).1
  have : CompactSpace (D v) := isCompact_iff_compactSpace.1 hDc.isCompact
  have hH1 := hM1.1.2.1
  have hG1 := as_res_gal p ρ h hH1 hM.1
  let ρ2 := as_tw p (ρ.comp (Subgroup.inclusion h)) f hTw.2.1
  have e2 : ∀ σ z, ρ2 σ z = f σ * (ρ.comp (Subgroup.inclusion h)) σ z * (f σ)⁻¹ := fun _ _ => rfl
  have hG2 : GalHyp p H1 F ρ2 := ⟨hG1.1, hH1, hG1.2.2.1, hG1.2.2.2.1,
    TruncatedMagnusSeries.CuspSections₃.sec_act_tw p _ ρ2 f hTw.1 e2 hG1.2.2.2.2.1,
    InertiaProjectiveLifting.SectionConsequences.g1_tr p _ ρ2 f e2 hTw.2.1 hTw.1 hG1.2.2.2.2.1 hH1 hG1.2.2.2.2.2⟩
  exact hC H1 (D v) ρ1 _ _ _ _ _ hM1 hZ1 (hD H1 F ρ2 (D v) ρ1 hG2 hDc hM1.1.2.2.2.1 hTw.2.2
    (hT H1 F _ ρ2 f hG1 hTw.1 hTw.2.1 e2 (as_res_j p ρ h J hQ hR hH1 hM.1.2.2.2.2.1 hJ)))

end
end AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly
