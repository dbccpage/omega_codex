import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CuspReduction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CuspReduction.CuspClassInvariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CuspReduction.ActionRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CharacterStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.WeakMarkings.U.CuspReduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.GM Topology Filter
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime chi)

noncomputable section

theorem two_cusps_to_one_reduction_atEveryPrime (p : ℕ) [Fact p.Prime] : Sub_Cut_atEveryPrime p := by
  intro hL X A c0 hAt _ hNS
  have hgi := (AbsoluteGrothendieck.ProPCurveIsomorphisms.isomorphism_hypotheses_hold_atEveryPrime p).gi
  obtain ⟨hx, -, -, N, hN, hT⟩ := AbsoluteGrothendieck.ProPCurveIsomorphisms.centralisers_torsion_holds_atEveryPrime p X
  obtain ⟨N0, h0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  obtain ⟨V, hV, hVn, hVN⟩ : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ N :=
    ⟨N0.toSubgroup, N0.isOpen', N0.isNormal', fun v hv => h0 hv⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hV).isCompact
  obtain ⟨g, m, α, β, y, hM, hC, hl⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n _ _ _ X.hyp.1.2.2.1 X.hyp.2.1 V hV c0
  have hne := AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup.cusp_generator_ne_one₂_atEveryPrime hgi hx hV hC
  obtain ⟨H1, hH1, ρU, hρU, hMU, -, hWU⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp
    V g (m + 1) α β y hV hM hC
  have hk := fun e => (hC.1 e).elim fun b hb => exists_isOpen_rho1_cusp_eq_conj_atEveryPrime A V hV (y e) (hne e) b hb
  choose ye O continuous_family₂ cuspParam_one hO hO1 hOk using hk
  obtain ⟨OH, hOH, hOHe⟩ := isOpen_induced_iff.1 hMU.1.2.1
  have hOH1 : (1 : padicAbsGaloisGroup p) ∈ OH := by
    have : (1 : padicInertiaSubgroup p) ∈ (H1 : Set (padicInertiaSubgroup p)) := H1.one_mem
    rw [← hOHe] at this
    exact this
  obtain ⟨U, hU, hUG, hUc⟩ := A.co_small V hV
  obtain ⟨OK, hOK, hyp228, hOKk⟩ := exists_isOpen_rho1_mem_subgroup_atEveryPrime A V hV
  obtain ⟨M, hMs⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (((hU.inter hOK).inter hOH).inter (isOpen_iInter_of_finite hO))
    ⟨⟨⟨U.one_mem, hyp228⟩, hOH1⟩, Set.mem_iInter.2 hO1⟩
  have hG : M.toSubgroup ≤ A.G1 := fun σ hσ => hUG (hMs hσ).1.1.1
  let H3 : Subgroup (padicInertiaSubgroup p) := M.toSubgroup.comap (padicInertiaSubgroup p).subtype
  have h31 : H3 ≤ H1 := fun τ hτ => by
    have : τ ∈ Subtype.val ⁻¹' OH := (hMs hτ).1.2
    rw [hOHe] at this
    exact this
  have h3o : IsOpen (H3 : Set (padicInertiaSubgroup p)) := M.isOpen'.preimage continuous_subtype_val
  have hk : ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ M.toSubgroup → ∀ v ∈ V, A.ρ1 σ v ∈ V :=
    fun σ hσ => hOKk σ (hMs hσ).1.1.2
  have hc : ∀ s t : A.G1, (s : padicAbsGaloisGroup p) ∈ M.toSubgroup → (t : padicAbsGaloisGroup p) ∈ M.toSubgroup → A.co s t ∈ V :=
    fun s t hs ht => hUc s t (hMs hs).1.1.1 (hMs ht).1.1.1
  have hρ : ∀ (σ : H3) (v : V), ((ρU.comp (Subgroup.inclusion h31) σ v : V) : X.F) =
      X.ρ ⟨σ, (h31.trans hH1) σ.2⟩ v := fun σ v => hρU _ v
  have hyp := marked_hypotheses_restrict_open_subgroup_atEveryPrime h31 ρU h3o hMU
  have hw := weights_zero_one_restrict_action h31 ρU (hWU X.w01)
  have hat := AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup.atCusp_of_continuous_padic_hom_atEveryPrime (h31.trans hH1) _ hρ hAt _
    (hl ▸ mem_procyclic_self₃ (y (Fin.last m) : X.F) : _ ∈ Cyc (X.x c0) ⊓ V).1 _ (continuous_family₂ _) (cuspParam_one _)
  have hin : Continuous (Subgroup.inclusion hG) := continuous_subtype_val.subtype_mk _
  let Y : CtxAtEveryPrime p := CtxAtEveryPrime.mk H3 V (ρU.comp (Subgroup.inclusion h31)) g (m + 1) α β y hyp hw
    ((AbsoluteGrothendieck.W71.w71_Ex_atEveryPrime p).2.2.1 H3 V _ g (m + 1) α β y hyp hw _ hat)
  let B : L0.ArithAtEveryPrime Y :=
    { G1 := M.toSubgroup
      G1_open := M.isOpen'
      ρ1 := restrictedAction₂AtEveryPrime A V hG hk hc
      co := restrictedFactorSystemAtEveryPrime A V hG hc
      cont := (A.cont.comp ((hin.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      co_cont := (A.co_cont.comp ((hin.comp continuous_fst).prodMk (hin.comp continuous_snd))).subtype_mk _
      ρ_mul := fun s t v => Subtype.ext (A.ρ_mul (Subgroup.inclusion hG s) (Subgroup.inclusion hG t) (v : V))
      co_co := fun s t u => Subtype.ext
        (A.co_co (Subgroup.inclusion hG s) (Subgroup.inclusion hG t) (Subgroup.inclusion hG u))
      co_one_left := fun t => Subtype.ext (A.co_one_left (Subgroup.inclusion hG t))
      co_one_right := fun t => Subtype.ext (A.co_one_right (Subgroup.inclusion hG t))
      co_in := fun s t hs ht => Subtype.ext (A.co_in (Subgroup.inclusion hG s) (Subgroup.inclusion hG t) hs ht)
      mem := fun _ => Iff.rfl
      res := fun τ σ e => MulEquiv.ext fun v => Subtype.ext (by
        refine Eq.trans ?_ (hρ τ v).symm
        rw [← A.res ⟨τ, (h31.trans hH1) τ.2⟩ (Subgroup.inclusion hG σ) e]
        rfl)
      u := A.u.comp (Subgroup.inclusion hG)
      u_cont := A.u_cont.comp hin
      u_in := fun σ hσ => A.u_in (Subgroup.inclusion hG σ) hσ
      marked := fun c => ⟨ye c, continuous_family₂ c, cuspParam_one c, fun σ => by
        obtain ⟨w, hw, e⟩ := hOk c (Subgroup.inclusion hG σ) (Set.mem_iInter.1 (hMs σ.2).2 c)
        exact ⟨⟨w, hw⟩, Subtype.ext e⟩⟩
      ht := ht1_restrict hG V hV A.ρ1 _ (coe_restrictedAction_atEveryPrime A V hG hk hc) A.ht }
  obtain ⟨G4, h4, h5⟩ := hL Y B (Fin.last m) hat (two_le_card_cusps₂_atEveryPrime hVN hT hC hne)
    (AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup.procyclic_condition_open_subgroup_atEveryPrime (h31.trans hH1) _ hρ hgi hC hNS)
  exact ⟨G4 ⊓ M.toSubgroup, h4.inter M.isOpen', fun σ hσ => h5 ⟨σ, hσ.2⟩ hσ.1⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CuspReduction
