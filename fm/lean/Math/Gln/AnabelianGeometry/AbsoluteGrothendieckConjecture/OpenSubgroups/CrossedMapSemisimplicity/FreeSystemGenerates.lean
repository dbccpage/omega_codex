import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem isLocallyConstant_coset_of_isOpen {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (U : Subgroup F) (hU : IsOpen (U : Set F)) :
    IsLocallyConstant (fun g : F => (g : F ⧸ U)) := by
  intro s
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun u => g * u) '' (U : Set F), ?_, ?_, ⟨1, U.one_mem, by simp⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    show ((g * u : F) : F ⧸ U) ∈ s
    have : ((g * u : F) : F ⧸ U) = (g : F ⧸ U) := by
      rw [QuotientGroup.eq]; simpa using U.inv_mem hu
    rw [this]; exact hg
  · exact (Homeomorph.mulLeft g).isOpenMap _ hU

theorem eq_top_of_isClosed_of_freeSystem_mem {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {h : ℕ}
    {x : Fin h → (⊤ : Subgroup F)} (hx : FreeSys p ⊤ h x) (K : Subgroup F)
    (hK : IsClosed (K : Set F)) (hxK : ∀ i, (x i : F) ∈ K) : K = ⊤ := by
  classical
  by_contra hne
  obtain ⟨L, hLo, hKL, hLne⟩ : ∃ L : Subgroup F, IsOpen (L : Set F) ∧ K ≤ L ∧ L ≠ ⊤ := by
    by_contra hall
    push Not at hall
    apply hne
    have h1 := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨K, hK⟩ : ClosedSubgroup F)
    have h2 : K = sInf {N : Subgroup F | IsOpen (N : Set F) ∧ K ≤ N} := h1
    rw [h2, sInf_eq_top]
    rintro N ⟨hNo, hKN⟩
    exact hall N hNo hKN
  obtain ⟨U0, hU0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hLo L.one_mem
  set U : Subgroup F := U0.toSubgroup with hUdef
  haveI hUn : U.Normal := U0.isNormal'
  have hUo : IsOpen (U : Set F) := U0.isOpen'
  have hUL : U ≤ L := fun g hg => hU0 hg
  obtain ⟨n, hn⟩ := hP U hUo hUn
  have hcard : Nat.card (F ⧸ U) = p ^ n := hn
  haveI : Finite (F ⧸ U) := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hPP : IsPGroup p (F ⧸ U) := IsPGroup.of_card hcard
  set H : Subgroup (F ⧸ U) := L.map (QuotientGroup.mk' U) with hHdef
  have hHne : H ≠ ⊤ := by
    intro hH
    apply hLne
    rw [eq_top_iff]
    intro g _
    have : ((g : F ⧸ U)) ∈ H := by rw [hH]; trivial
    obtain ⟨l, hl, hlg⟩ := Subgroup.mem_map.mp this
    have h3 : l⁻¹ * g ∈ U := QuotientGroup.eq.mp hlg
    have : g = l * (l⁻¹ * g) := by group
    rw [this]
    exact L.mul_mem hl (hUL h3)
  haveI : Finite (Subgroup (F ⧸ U)) :=
    Finite.of_injective (fun H : Subgroup (F ⧸ U) => (H : Set (F ⧸ U))) SetLike.coe_injective
  haveI : IsCoatomic (Subgroup (F ⧸ U)) := isCoatomic_of_orderTop_gt_wellFounded wellFounded_gt
  obtain ⟨M, hM, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hHne
  haveI := hPP.isNilpotent
  haveI hMn : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M (hnc := normalizerCondition_of_isNilpotent) (hmax := hM)
  have hQ : IsPGroup p ((F ⧸ U) ⧸ M) := hPP.to_quotient M
  let t1 : (⊤ : Subgroup F) →* (F ⧸ U) ⧸ M :=
    (QuotientGroup.mk' M).comp ((QuotientGroup.mk' U).comp (⊤ : Subgroup F).subtype)
  have hlc : IsLocallyConstant t1 := by
    have h0 : IsLocallyConstant (fun g : (⊤ : Subgroup F) => ((g : F) : F ⧸ U)) :=
      (isLocallyConstant_coset_of_isOpen U hUo).comp_continuous continuous_subtype_val
    exact h0.comp (fun q : F ⧸ U => (q : (F ⧸ U) ⧸ M))
  obtain ⟨t, -, hu⟩ := hx ((F ⧸ U) ⧸ M) hQ (fun _ => 1)
  have e1 := hu t1 ⟨hlc, fun i => by
    show ((((x i : F) : F ⧸ U)) : (F ⧸ U) ⧸ M) = 1
    rw [QuotientGroup.eq_one_iff]
    exact hHM (Subgroup.mem_map_of_mem _ (hKL (hxK i)))⟩
  have e2 := hu 1 ⟨IsLocallyConstant.const 1, fun i => rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∉ M := by
    by_contra hz; push Not at hz
    exact hM.1 (eq_top_iff.mpr fun z _ => hz z)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  have := DFunLike.congr_fun (e1.trans e2.symm) ⟨g, trivial⟩
  apply hz
  have h4 : ((((g : F) : F ⧸ U)) : (F ⧸ U) ⧸ M) = 1 := this
  exact (QuotientGroup.eq_one_iff _).mp h4

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity
