import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.ProcyclicAndRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.Cusps

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GM

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_stable_open_subgroup_two_cusps_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) : Sub_Cut_atEveryPrime p := by
  intro X A c0 hAt hNS
  have hCus := h.w.w.cuspCondition₂
  obtain ⟨hx, -, -, N, hN, hT⟩ := hZ X
  obtain ⟨V, hV, hVn, hVN, hVs⟩ := exists_open_normal_stable_le_atEveryPrime A N hN
  have : CompactSpace V := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hV).isCompact
  obtain ⟨g, m, α, β, y, hM, hC, hl⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n _ _ _ X.hyp.1.2.2.1 X.hyp.2.1 V hV c0
  have hne := cusp_generator_ne_one₂_atEveryPrime h.gi hx hV hC
  obtain ⟨H1, hH1, ρU, hρU, hMU, -, hWU⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp
    V g (m + 1) α β y hV hM hC
  have hk := fun e => (hC.1 e).elim fun b hb => exists_nhds_action_cusp_eq_conj_cyclotomic_atEveryPrime hCus A V hV (y e) (hne e) b hb
  choose ye O continuous_family₂ cuspParam_one hO hO1 hOk using hk
  obtain ⟨OH, hOH, hOHe⟩ := isOpen_induced_iff.1 hMU.1.2.1
  have hOH1 : (1 : padicAbsGaloisGroup p) ∈ OH := by
    have : (1 : padicInertiaSubgroup p) ∈ (H1 : Set (padicInertiaSubgroup p)) := H1.one_mem
    rw [← hOHe] at this
    exact this
  obtain ⟨M, hMs⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((A.G1_open.inter hOH).inter (isOpen_iInter_of_finite hO)) ⟨⟨A.G1.one_mem, hOH1⟩, Set.mem_iInter.2 hO1⟩
  have hG : M.toSubgroup ≤ A.G1 := fun σ hσ => (hMs hσ).1.1
  let H3 : Subgroup (padicInertiaSubgroup p) := M.toSubgroup.comap (padicInertiaSubgroup p).subtype
  have h31 : H3 ≤ H1 := fun τ hτ => by
    have : τ ∈ Subtype.val ⁻¹' OH := (hMs hτ).1.2
    rw [hOHe] at this
    exact this
  have h3o : IsOpen (H3 : Set (padicInertiaSubgroup p)) := M.isOpen'.preimage continuous_subtype_val
  have hkeep : ∀ σ : M.toSubgroup, ∀ v ∈ V, A.ρ1.comp (Subgroup.inclusion hG) σ v ∈ V := fun σ => hVs _
  have hρ : ∀ (σ : H3) (v : V), ((ρU.comp (Subgroup.inclusion h31) σ v : V) : X.F) =
      X.ρ ⟨σ, (h31.trans hH1) σ.2⟩ v := fun σ v => hρU _ v
  refine ⟨V, inferInstance, M.toSubgroup, H3, restrictActionToStableSubgroup V _ hkeep, ρU.comp (Subgroup.inclusion h31), g, m + 1, α, β,
    y, Fin.last m, hV, hVn, hVs, hG, fun τ σ v e => ?_, marked_hypotheses_restrict_open_subgroup_atEveryPrime h31 ρU h3o hMU, weights_zero_one_restrict_action h31 ρU (hWU X.w01),
    ⟨M.isOpen', restrictActionToStableSubgroup_cont V _ hkeep (A.cont.comp ((Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd)), fun _ => Iff.rfl,
      fun τ σ e => ?_, fun c => ⟨ye c, continuous_family₂ c, cuspParam_one c, fun σ => ?_⟩⟩,
    hodgeTate_restrict_openSubgroup hG V hV A.ρ1 _ (fun _ _ => rfl) A.ht,
    atCusp_of_continuous_padic_hom_atEveryPrime (h31.trans hH1) _ hρ hAt _ (hl ▸ mem_procyclic_self₃ (y (Fin.last m) : X.F) : _ ∈ Cyc (X.x c0) ⊓ V).1 _
      (continuous_family₂ _) (cuspParam_one _),
    two_le_card_cusps_atEveryPrime A hCus hV hVN hT hC hne, procyclic_condition_open_subgroup_atEveryPrime (h31.trans hH1) _ hρ h.gi hC hNS, hC, euler_char_le_index_mul_of_markSys_atEveryPrime X V hV hM⟩
  · obtain rfl : Subgroup.inclusion hG τ = σ := Subtype.ext e
    rfl
  · refine MulEquiv.ext fun v => Subtype.ext ?_
    rw [hρ, ← A.res ⟨τ, (h31.trans hH1) τ.2⟩ (Subgroup.inclusion hG σ) e]
    rfl
  · obtain ⟨w, hw, e⟩ := hOk c (Subgroup.inclusion hG σ) (Set.mem_iInter.1 (hMs σ.2).2 c)
    exact ⟨⟨w, hw⟩, Subtype.ext e⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup
