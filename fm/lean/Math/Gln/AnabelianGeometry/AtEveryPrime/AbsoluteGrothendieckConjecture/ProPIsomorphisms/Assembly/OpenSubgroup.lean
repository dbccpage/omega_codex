import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.OpenSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.ProcyclicAndRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.Cusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement


namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductTowers.GM AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup

theorem exists_open_nhds_one_stabilising_subgroup_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ W : Set (padicAbsGaloisGroup p), IsOpen W ∧ 1 ∈ W ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ W → ∀ v ∈ V, A.ρ1 σ v ∈ V := by
  obtain ⟨u, w, h1, -, h3, h4, h5⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : A.G1)))
    (Subgroup.isClosed_of_isOpen _ hV).isCompact (hV.preimage A.cont) (by
      rintro ⟨σ, v⟩ ⟨rfl, hv⟩
      simpa using hv)
  refine ⟨Subtype.val '' u, A.G1_open.isOpenMap_subtype_val _ h1, ⟨1, h3 rfl, rfl⟩, ?_⟩
  rintro σ ⟨τ, ht, e⟩ v hv
  obtain rfl : τ = σ := Subtype.ext e
  exact h5 (show (τ, v) ∈ u ×ˢ w from ⟨ht, h4 hv⟩)

theorem stableOpenNormalSubgroups_of_centralisers_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) : StableOpenNormalSubgroups₂AtEveryPrime p := by
  intro X A
  refine ⟨fun N hN => ?_, fun c0 V hAt hV hVn => ?_⟩
  · obtain ⟨V, a, b, c, d⟩ := exists_open_normal_stable_le_atEveryPrime A N hN
    exact ⟨V, c, a, b, d⟩
  have hCus := h.w.w.cuspCondition₂
  have hx := (hZ X).1
  obtain ⟨W, hW1, hW2, hW3⟩ := exists_open_nhds_one_stabilising_subgroup_atEveryPrime A hV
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
    (((A.G1_open.inter hW1).inter hOH).inter (isOpen_iInter_of_finite hO))
    ⟨⟨⟨A.G1.one_mem, hW2⟩, hOH1⟩, Set.mem_iInter.2 hO1⟩
  have hG : M.toSubgroup ≤ A.G1 := fun σ hσ => (hMs hσ).1.1.1
  let H3 : Subgroup (padicInertiaSubgroup p) := M.toSubgroup.comap (padicInertiaSubgroup p).subtype
  have h31 : H3 ≤ H1 := fun τ hτ => by
    have : τ ∈ Subtype.val ⁻¹' OH := (hMs hτ).1.2
    rw [hOHe] at this
    exact this
  have h3o : IsOpen (H3 : Set (padicInertiaSubgroup p)) := M.isOpen'.preimage continuous_subtype_val
  have hkeep : ∀ σ : M.toSubgroup, ∀ v ∈ V, A.ρ1.comp (Subgroup.inclusion hG) σ v ∈ V := fun σ =>
    hW3 _ (hMs σ.2).1.1.2
  have hρ : ∀ (σ : H3) (v : V), ((ρU.comp (Subgroup.inclusion h31) σ v : V) : X.F) =
      X.ρ ⟨σ, (h31.trans hH1) σ.2⟩ v := fun σ v => hρU _ v
  have hE : Ext p (restrictActionToStableSubgroup V _ hkeep) (ρU.comp (Subgroup.inclusion h31)) y := by
    refine ⟨M.isOpen', restrictActionToStableSubgroup_cont V _ hkeep (A.cont.comp ((Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd)), fun _ => Iff.rfl,
      fun τ σ e => ?_, fun c => ⟨ye c, continuous_family₂ c, cuspParam_one c, fun σ => ?_⟩⟩
    · refine MulEquiv.ext fun v => Subtype.ext ?_
      rw [hρ, ← A.res ⟨τ, (h31.trans hH1) τ.2⟩ (Subgroup.inclusion hG σ) e]
      rfl
    · obtain ⟨w, hw, e⟩ := hOk c (Subgroup.inclusion hG σ) (Set.mem_iInter.1 (hMs σ.2).2 c)
      exact ⟨⟨w, hw⟩, Subtype.ext e⟩
  have hA := atCusp_of_continuous_padic_hom_atEveryPrime (h31.trans hH1) _ hρ hAt _
    (hl ▸ mem_procyclic_self₃ (y (Fin.last m) : X.F) : _ ∈ Cyc (X.x c0) ⊓ V).1 _ (continuous_family₂ _) (cuspParam_one _)
  refine ⟨_, cuspSectionArithActionAtEveryPrime h.w.w.ex (marked_hypotheses_restrict_open_subgroup_atEveryPrime h31 ρU h3o hMU) (weights_zero_one_restrict_action h31 ρU (hWU X.w01)) hA hE
    (hodgeTate_restrict_openSubgroup hG V hV A.ρ1 _ (fun _ _ => rfl) A.ht), V.subtype, Fin.last m,
    ⟨continuous_subtype_val, Subtype.val_injective, by rwa [Subgroup.range_subtype], by rwa [Subgroup.range_subtype],
      hG, fun τ σ v e => ?_, fun e s => ?_, fun c t => ?_⟩, Subgroup.range_subtype V, hA,
    fun hT => two_le_card_cusps_atEveryPrime A hCus hV le_rfl hT hC hne⟩
  · obtain rfl : Subgroup.inclusion hG τ = σ := Subtype.ext e
    rfl
  · obtain ⟨c, t, ht⟩ := hC.1 e
    refine ⟨c, s * t, fun v => ?_⟩
    show (v : V) ∈ Cyc (s * y e * s⁻¹) ↔ ((v : V) : X.F) ∈ _
    rw [mem_cyc_conj_iff_conj_mem₂, mem_cyc_iff_coe_mem_cyc₂, ht, Subgroup.mem_inf, and_iff_left (Subtype.property _), mem_cyc_conj_iff_conj_mem₂, mem_cyc_conj_iff_conj_mem₂]
    simp [mul_assoc]
  · obtain ⟨e, w, hw, ht⟩ := hC.2 c t
    refine ⟨e, ⟨w, hw⟩, fun v => ?_⟩
    show (v : V) ∈ Cyc ((⟨w, hw⟩ : V) * y e * (⟨w, hw⟩ : V)⁻¹) ↔ ((v : V) : X.F) ∈ _
    rw [mem_cyc_iff_coe_mem_cyc₂]
    show _ ∈ Cyc (w * y e * w⁻¹) ↔ _
    rw [← ht, Subgroup.mem_inf, and_iff_left (Subtype.property _)]

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
