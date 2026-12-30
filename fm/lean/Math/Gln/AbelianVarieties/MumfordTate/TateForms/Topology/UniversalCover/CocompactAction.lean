import Gln.AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Sheets
import Gln.AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.PathLifting

open Matrix Topology Filter Metric PowerSeries
open scoped Pointwise ContDiff

noncomputable section
namespace MumfordTateTateForms.V

variable {Z : Type} [TopologicalSpace Z] {x : Z} [LocallyPathConnectedSpace Z] [ConnectedSpace Z]
  (h : ∀ p : Z, ∃ U, Good U ∧ p ∈ U)
include h

theorem universalCover_simplyConnected : SimplyConnectedSpace (UniversalCover₂ x) := by
  have cov := isCoveringMap_universalCover_proj (x := x) h
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨?_, fun a b => ⟨fun c c' => ?_⟩⟩
  · let b0 : UniversalCover₂ x := ⟨x, Path.Homotopic.Quotient.refl x⟩
    suffices H : ∀ y : UniversalCover₂ x, Joined b0 y from
      ⟨⟨b0⟩, fun y y' => (H y).symm.trans (H y')⟩
    rintro ⟨p, c⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    let Γ := cov.liftPath γ.toContinuousMap b0 γ.source
    have hl : (fun y : UniversalCover₂ x => y.1) ∘ Γ = γ.toContinuousMap := cov.liftPath_lifts _ _ _
    have h0 : Γ 0 = b0 := cov.liftPath_zero _ _ _
    have hp : (Γ 1).1 = p := by
      have := congrFun hl 1
      simpa using this
    have e := lift_endpoint_snd_eq_trans_projection h Γ h0 rfl (γ.cast rfl hp) (fun t => (congrFun hl t).symm)
    have h1 : Γ 1 = ⟨p, Path.Homotopic.Quotient.mk γ⟩ := by
      refine Sigma.ext hp ?_
      rw [e]
      change HEq ((Path.Homotopic.Quotient.refl x).trans
        (Path.Homotopic.Quotient.mk (γ.cast rfl hp))) (Path.Homotopic.Quotient.mk γ)
      rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.mk_cast]
      exact Path.Homotopic.Quotient.cast_heq _ _
    exact ⟨⟨Γ, h0, h1⟩⟩
  · obtain ⟨Γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    obtain ⟨Γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective c'
    apply cov.injective_path_homotopic_map a b
    simp only
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    have e1 := lift_endpoint_snd_eq_trans_projection h Γ.toContinuousMap Γ.source Γ.target
      (Γ.map universalCover_continuous_fst) (fun _ => rfl)
    have e2 := lift_endpoint_snd_eq_trans_projection h Γ'.toContinuousMap Γ'.source Γ'.target
      (Γ'.map universalCover_continuous_fst) (fun _ => rfl)
    exact (homotopicQuotient_trans_left_cancel₂ _ _ _).mp (e1.symm.trans e2)

theorem universalCover_t2Space [T2Space Z] : T2Space (UniversalCover₂ x) := by
  refine ⟨fun y z hyz => ?_⟩
  by_cases hf : y.1 = z.1
  · obtain ⟨g, rfl⟩ := universalCover_exists_smul_of_fst_eq hf
    have hg : g ≠ 1 := by
      rintro rfl
      exact hyz (one_smul _ y).symm
    obtain ⟨U, hU, hyU⟩ := h y.1
    exact ⟨sheet U y, sheet U (g • y), isOpen_sheet_of_isOpen hU.1 y, isOpen_sheet_of_isOpen hU.1 _,
      mem_sheet_self_of_fst_mem y hyU, mem_sheet_self_of_fst_mem (g • y) hyU, disjoint_sheet_smul_of_ne_one hU y hg⟩
  · obtain ⟨A, B, hA, hB, hyA, hzB, hAB⟩ := t2_separation hf
    exact ⟨(fun q : UniversalCover₂ x => q.1) ⁻¹' A, (fun q : UniversalCover₂ x => q.1) ⁻¹' B, hA.preimage universalCover_continuous_fst,
      hB.preimage universalCover_continuous_fst, hyA, hzB, hAB.preimage _⟩

theorem universalCover_properlyDiscontinuous [T2Space Z] : ProperlyDiscontinuousSMul (FundamentalGroup Z x) (UniversalCover₂ x) := by
  refine ⟨fun {K L} hK hL => ?_⟩
  let P : Set (UniversalCover₂ x × UniversalCover₂ x) → Prop := fun s =>
    {g : FundamentalGroup Z x | ∃ q ∈ s, g • q.1 = q.2}.Finite
  have hP : P (K ×ˢ L) := by
    refine (hK.prod hL).induction_on (p := P) ?_ ?_ ?_ ?_
    · exact Set.finite_empty.subset (by rintro g ⟨q, hq, -⟩; exact hq)
    · intro s t hst ht
      exact ht.subset (fun g ⟨q, hq, e⟩ => ⟨q, hst hq, e⟩)
    · intro s t hs ht
      exact (hs.union ht).subset (fun g ⟨q, hq, e⟩ =>
        hq.elim (fun hq => Or.inl ⟨q, hq, e⟩) (fun hq => Or.inr ⟨q, hq, e⟩))
    · rintro ⟨y, z⟩ -
      by_cases hf : y.1 = z.1
      · obtain ⟨g0, rfl⟩ := universalCover_exists_smul_of_fst_eq hf
        obtain ⟨U, hU, hyU⟩ := h y.1
        refine ⟨sheet U y ×ˢ sheet U (g0 • y), mem_nhdsWithin_of_mem_nhds
          (prod_mem_nhds ((isOpen_sheet_of_isOpen hU.1 y).mem_nhds (mem_sheet_self_of_fst_mem y hyU))
            ((isOpen_sheet_of_isOpen hU.1 _).mem_nhds (mem_sheet_self_of_fst_mem (g0 • y) hyU))), ?_⟩
        refine (Set.finite_singleton g0).subset ?_
        rintro g ⟨q, ⟨hq1, hq2⟩, e⟩
        by_contra hne
        have h3 : g • q.1 ∈ sheet U (g • y) := (smul_sheet g U y q.1).mpr hq1
        rw [e] at h3
        exact Set.disjoint_left.mp (disjoint_sheet_smul_smul_of_ne hU y (Ne.symm hne)) hq2 h3
      · obtain ⟨A, B, hA, hB, hyA, hzB, hAB⟩ := t2_separation hf
        refine ⟨((fun q : UniversalCover₂ x => q.1) ⁻¹' A) ×ˢ ((fun q : UniversalCover₂ x => q.1) ⁻¹' B),
          mem_nhdsWithin_of_mem_nhds (prod_mem_nhds
            ((hA.preimage universalCover_continuous_fst).mem_nhds hyA) ((hB.preimage universalCover_continuous_fst).mem_nhds hzB)), ?_⟩
        refine Set.finite_empty.subset ?_
        rintro g ⟨q, ⟨hq1, hq2⟩, e⟩
        have h3 : (g • q.1).1 ∈ B := by rw [e]; exact hq2
        exact Set.disjoint_left.mp hAB hq1 h3
  refine hP.subset ?_
  intro g hg
  obtain ⟨_, ⟨k, hk, rfl⟩, hl⟩ := hg
  exact ⟨(k, g • k), ⟨hk, hl⟩, rfl⟩

theorem universalCover_cocompact [T2Space Z] [CompactSpace Z] :
    ∃ K : Set (UniversalCover₂ x), IsCompact K ∧ ∀ y : UniversalCover₂ x, ∃ g : FundamentalGroup Z x, g • y ∈ K := by
  haveI : PathConnectedSpace Z := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hloc : ∀ p : Z, ∃ C : Set (UniversalCover₂ x), IsCompact C ∧
      ∃ N, N ∈ 𝓝 p ∧ ∀ q ∈ N, ∃ c ∈ C, c.1 = q := by
    intro p
    obtain ⟨U, hU, hpU⟩ := h p
    let y0 : UniversalCover₂ x := ⟨p, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x p)⟩
    obtain ⟨e, -, he2, he3⟩ := hU.homeo y0 hpU
    obtain ⟨N, hN, hNU, hNc⟩ := local_compact_nhds (hU.1.mem_nhds hpU)
    have hNt : N ⊆ e.target := by rw [he2]; exact hNU
    refine ⟨e.symm '' N, hNc.image_of_continuousOn (e.continuousOn_symm.mono hNt), N, hN,
      fun q hq => ⟨e.symm q, ⟨q, hq, rfl⟩, ?_⟩⟩
    rw [← he3]
    exact e.right_inv (hNt hq)
  choose C hC N hN hCN using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover N (fun p _ => hN p)
  refine ⟨⋃ p ∈ t, C p, t.isCompact_biUnion (fun p _ => hC p), fun y => ?_⟩
  obtain ⟨p, hpt, hyp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y.1))
  obtain ⟨c, hc, hcy⟩ := hCN p y.1 hyp
  obtain ⟨g, hg⟩ := universalCover_exists_smul_of_fst_eq (y := c) (y' := y) hcy
  exact ⟨g⁻¹, Set.mem_iUnion₂.mpr ⟨p, hpt, by rw [hg, inv_smul_smul]; exact hc⟩⟩

end MumfordTateTateForms.V
