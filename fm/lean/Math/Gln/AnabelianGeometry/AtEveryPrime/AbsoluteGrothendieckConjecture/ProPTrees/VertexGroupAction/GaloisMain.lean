import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.GaloisMain
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.CuspClassExponent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.RetractSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.NormalisingSection

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 H : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {D : Subgroup F}

theorem galHyp_vertexGroup_of_twistOn_atEveryPrime (hL : FiniteRankClosedSubgroupRetract p) (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (hD : IsClosed (D : Set F))
    (hFr : IsFreeProP p (⊤ : Subgroup D)) {h : H ≤ H0} {f : H → F} {ρ1 : H →* MulAut D}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hT : TwistOn p ρ D H h f ρ1) (hA : isJointlyContinuousAction p H D ρ1) :
    FreeProPGaloisHypothesesAtEveryPrime p H D ρ1 ∧ (∀ d ∈ GaloisEigenclassElements p ρ1, (d : F) ∈ GaloisEigenclassElements p ρ) ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1) := by
  obtain ⟨hf, hcoc, hρ1⟩ := hT
  let ρH : H →* MulAut F := ρ.comp (Subgroup.inclusion h)
  have hcocH : ∀ σ τ, f (σ * τ) = f σ * ρH σ (f τ) := hcoc
  let ρ' : H →* MulAut F := MonoidHom.mk' (fun σ => MulAut.conj (f σ) * ρH σ) fun σ τ => by
    ext z
    simp [hcocH, mul_assoc]
  have hk : ∀ σ z, ρ' σ z = f σ * ρH σ z * (f σ)⁻¹ := fun _ _ => rfl
  have hAH : isJointlyContinuousAction p H F ρH :=
    Continuous.comp (g := fun q : H0 × F => ρ q.1 q.2) hG.2.2.2.2.1
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  have hA' : isJointlyContinuousAction p H F ρ' :=
    ((hf.comp continuous_fst).mul hAH).mul (hf.comp continuous_fst).inv
  have hGH : openSubgroupHomologyHodgeTate p H F ρH := by
    intro U hU
    obtain ⟨H', h1, -, h3, h4⟩ := hG.2.2.2.2.2 U hU
    refine ⟨H' ⊓ H, by rw [Subgroup.coe_inf]; exact h1.inter hH, inf_le_right,
      fun σ hσ => h3 ⟨σ, h σ.2⟩ hσ.1, fun φ hφ => ?_⟩
    obtain ⟨n, c, ψ, k, hψ, he⟩ := h4 φ hφ
    exact ⟨n, c, ψ, k, fun i => ⟨(hψ i).1, fun σ hσ => (hψ i).2 ⟨σ, h σ.2⟩ hσ.1⟩, he⟩
  have hG' : FreeProPGaloisHypothesesAtEveryPrime p H F ρ' := ⟨hG.1, hH, hG.2.2.1, hG.2.2.2.1, hA',
    g1_tr p ρH ρ' f hk hcocH hf hAH hH hGH⟩
  have hρ : ∀ σ (d : D), ((ρ1 σ d : D) : F) = ρ' σ d := hρ1
  refine ⟨⟨hG.1, hH, proP_subgroup_of_proP p hG.2.2.1 D, hFr, hA, vertexAction_g1_atEveryPrime p ρ' ρ1 hL hD hG' hFr hA hρ⟩, fun d hd => ?_,
    fun hW => vertexAction_w01_atEveryPrime p ρ' ρ1 hL hD hG' hFr hA hρ (w01_tr p ρH ρ' f hk hcocH hf hAH hH ?_)⟩
  · have h1 := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.coe_mem_ZG_of_mem_ZG_restrict p (ρ := ρ') (h10 := le_rfl) ρ1 hρ hG'.2.2.2.2.2 d hd
    have h2 := ZG_subset_ZG_of_sections p ρ' ρH (fun σ => (f σ)⁻¹) (fun σ z => by rw [hk]; group)
      (fun σ τ => by rw [hcocH, hk, map_inv]; group) hf.inv hA' hH h1
    intro V hV hdV
    obtain ⟨H', h3, h4, h5, h6⟩ := h2 V hV hdV
    exact ⟨H', h3, h4.trans h, fun σ hσ => h5 ⟨σ, h4 hσ⟩ hσ, fun σ hσ => h6 ⟨σ, h4 hσ⟩ hσ⟩
  · intro V H' k φ hV hH' hle h0 hφ
    exact hW V H' k φ hV hH' (hle.trans h) h0 ⟨hφ.1, fun σ hσ => hφ.2 ⟨σ, hle hσ⟩ hσ⟩

end

theorem galois_stableUnderOpenSubgroup_holds₃_atEveryPrime : GaloisActionStepAtEveryPrime p := by
  intro hL H0 F _ _ _ _ _ _ ρ g n α β x hM k z D g' n' α' β' y hD hM' hz hy hK hPer hZ
  have hP : ProP p F := hM.1.2.2.1
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨H1, h, f, ρ1, hH1, hTw, hA⟩ := sec_main_atEveryPrime p H0 F ρ g n α β x hM D hD hK
  choose Hy hHyo hHy hky using vertexCuspsPreserved_holds_atEveryPrime p H0 F ρ g n α β x hM k z D g' n' α' β' y hD hM'
    (fun s => ⟨(hz s).1, Top.openKeepsCyclicClass_of_openActsByCyclotomicOnClass p (hz s).2⟩) hy hPer H1 h f ρ1 hH1 hTw hA
  choose ez hez hez1 Hz hHzo hHz hkz using fun s => (hz s).2
  let H2 : Subgroup (padicInertiaSubgroup p) := H1 ⊓ ((⨅ e, Hy e) ⊓ ⨅ s, Hz s)
  have h21 : H2 ≤ H1 := inf_le_left
  have hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p)) := by
    simp only [H2, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH1.inter ((isOpen_iInter_of_finite hHyo).inter (isOpen_iInter_of_finite hHzo))
  let ρ2 : H2 →* MulAut D := ρ1.comp (Subgroup.inclusion h21)
  have hinc : Continuous (Subgroup.inclusion h21) := continuous_subtype_val.subtype_mk _
  have hT2 : TwistOn p ρ D H2 (h21.trans h) (fun σ => f (Subgroup.inclusion h21 σ)) ρ2 :=
    ⟨hTw.1.comp hinc, fun σ τ => hTw.2.1 (Subgroup.inclusion h21 σ) (Subgroup.inclusion h21 τ),
      fun σ d => hTw.2.2 (Subgroup.inclusion h21 σ) d⟩
  have hA2 : isJointlyContinuousAction p H2 D ρ2 :=
    Continuous.comp (g := fun q : H1 × D => ρ1 q.1 q.2) hA ((hinc.comp continuous_fst).prodMk continuous_snd)
  have hFr : IsFreeProP p (⊤ : Subgroup D) := by
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := hM'.1; omega⟩
    exact GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_free α' β' y hM'
  obtain ⟨h1, h2, h3⟩ := galHyp_vertexGroup_of_twistOn_atEveryPrime p hL hM.1 hD hFr hH2 hT2 hA2
  refine ⟨H2, h21.trans h, _, ρ2, hT2, ⟨h1, hM', fun e => ?_⟩, fun d hd => hPer d (hZ (h2 d hd)), h3⟩
  obtain ⟨e0, he0, overlapIso_one_tmul, -⟩ := exists_padicInt_hom_range_cyc p (proP_subgroup_of_proP p hP D) (y e)
  refine ⟨e0, he0, overlapIso_one_tmul, fun σ => ?_⟩
  let τ : H1 := Subgroup.inclusion h21 σ
  let σ0 : H0 := ⟨σ, h τ.2⟩
  obtain ⟨μ, ε, hε, hε1, w, hw⟩ := exists_classExponent_of_conjCyc p (proP_subgroup_of_proP p hP D) (T := ρ1 τ)
    (hky e τ (Subgroup.mem_iInf.1 σ.2.2.1 e))
  obtain ⟨s, u, hsu⟩ := hy e
  have h4 : μ = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) := by
    refine classExponent_unique p hP hM.2.1 (T := ρ σ0) (maxCyc_of_cyc_eq hsu (maxCyc_conj_of_maxCyc u (hz s).1))
      ⟨D.subtype.comp ε, continuous_subtype_val.comp hε, congrArg Subtype.val hε1, (f τ)⁻¹ * w, ?_⟩
      (classExponent_of_mem_cyc_conj p (hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)) (hsu ▸ grp_self _)
        ⟨ez s, hez s, hez1 s, hkz s σ0 (Subgroup.mem_iInf.1 σ.2.2.2 s)⟩)
    have h5 := hTw.2.2 τ (y e)
    rw [hw] at h5
    change (w : F) * ε _ * (w : F)⁻¹ = f τ * ρ σ0 (y e) * (f τ)⁻¹ at h5
    change _ = _ * (ε _ : F) * _
    calc ρ σ0 (y e) = (f τ)⁻¹ * (f τ * ρ σ0 (y e) * (f τ)⁻¹) * f τ := by group
      _ = _ := by rw [← h5]; group
  exact ⟨w, by rw [← h4, ← padicInt_hom_ext_one p ε e0 hε he0 (hε1.trans overlapIso_one_tmul.symm)]; exact hw⟩

end

end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
