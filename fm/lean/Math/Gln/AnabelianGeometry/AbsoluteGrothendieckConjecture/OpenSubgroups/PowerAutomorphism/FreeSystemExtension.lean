import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isLocallyConstant_quotientGroup_mk {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) :
    IsLocallyConstant (QuotientGroup.mk : G → G ⧸ N) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro c
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
  have : (QuotientGroup.mk : G → G ⧸ N) ⁻¹' {(z : G ⧸ N)} = (fun w => w⁻¹ * z) ⁻¹' (N : Set G) := by
    ext w; simp [QuotientGroup.eq]
  rw [this]
  exact hN.preimage (continuous_inv.mul continuous_const)

theorem isLocallyConstant_mk_comp_of_continuous {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) (f : F →* G)
    (hf : Continuous f) :
    IsLocallyConstant ((QuotientGroup.mk' N).comp (f.comp (⊤ : Subgroup F).subtype)) :=
  (isLocallyConstant_quotientGroup_mk N hN).comp_continuous (hf.comp continuous_subtype_val)

theorem exists_continuous_hom_of_freeSystem {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {h : ℕ} (x : Fin h → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ h x)
    {ι : Type} [Nonempty ι] (N : ι → Subgroup G) [∀ i, (N i).Normal] [∀ i, Finite (G ⧸ N i)]
    (hp : ∀ i, IsPGroup p (G ⧸ N i)) (ho : ∀ i, IsOpen (N i : Set G))
    (hd : ∀ i j, ∃ k, N k ≤ N i ⊓ N j) (hsep : ∀ w : G, (∀ i, w ∈ N i) → w = 1)
    (hb : ∀ U ∈ 𝓝 (1 : G), ∃ i, (N i : Set G) ⊆ U) (y : Fin h → G) :
    ∃ ψ : F →* G, Continuous ψ ∧ ∀ k, ψ (x k) = y k := by
  choose t ht using fun i => (hx (G ⧸ N i) (hp i) (fun k => (y k : G ⧸ N i))).exists
  have compat : ∀ i j (hij : N j ≤ N i) (g : (⊤ : Subgroup F)) (z : G),
      (z : G ⧸ N j) = t j g → (z : G ⧸ N i) = t i g := by
    intro i j hij g z hz
    have hij' : N j ≤ (N i).comap (MonoidHom.id G) := le_of_le_of_eq hij (Subgroup.comap_id (N i)).symm
    have hu := (hx (G ⧸ N i) (hp i) (fun k => (y k : G ⧸ N i))).unique
      (y₁ := (QuotientGroup.map (N j) (N i) (MonoidHom.id G) hij').comp (t j))
      ⟨(ht j).1.comp _, fun k => by simp [(ht j).2 k]⟩ (ht i)
    rw [← DFunLike.congr_fun hu g, MonoidHom.comp_apply, ← hz]
    rfl
  have key : ∀ g : F, ∃ z : G, ∀ i, (z : G ⧸ N i) = t i ⟨g, Subgroup.mem_top g⟩ := by
    intro g
    have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun i => {z : G | (z : G ⧸ N i) = t i ⟨g, Subgroup.mem_top g⟩}) ?_ ?_ ?_ ?_
    · obtain ⟨z, hz⟩ := hne
      exact ⟨z, fun i => Set.mem_iInter.1 hz i⟩
    · intro i j
      obtain ⟨k, hk⟩ := hd i j
      refine ⟨k, fun z hz => ?_, fun z hz => ?_⟩
      · exact compat i k (le_trans hk inf_le_left) _ z hz
      · exact compat j k (le_trans hk inf_le_right) _ z hz
    · intro i
      obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (t i ⟨g, Subgroup.mem_top g⟩)
      exact ⟨z, hz⟩
    · intro i
      exact ((isLocallyConstant_quotientGroup_mk (N i) (ho i)).isClosed_fiber _).isCompact
    · intro i
      exact (isLocallyConstant_quotientGroup_mk (N i) (ho i)).isClosed_fiber _
  have uniq : ∀ z z' : G, (∀ i, (z : G ⧸ N i) = (z' : G ⧸ N i)) → z = z' := by
    intro z z' hzz
    have := hsep (z⁻¹ * z') fun i => QuotientGroup.eq.1 (hzz i)
    rwa [inv_mul_eq_one] at this
  choose f hf using key
  let ψ : F →* G :=
    { toFun := f
      map_one' := uniq _ _ fun i => (hf 1 i).trans ((map_one (t i)).trans (map_one (QuotientGroup.mk' (N i))).symm)
      map_mul' := fun a b => uniq _ _ fun i => by
        rw [hf, QuotientGroup.mk_mul, hf, hf]
        exact map_mul (t i) ⟨a, Subgroup.mem_top a⟩ ⟨b, Subgroup.mem_top b⟩ }
  refine ⟨ψ, ?_, fun k => uniq _ _ fun i => (hf _ i).trans ((ht i).2 k)⟩
  rw [continuous_iff_continuousAt]
  intro g U hU
  have hV : {w : G | f g * w ∈ U} ∈ 𝓝 (1 : G) :=
    (continuous_const_mul (f g)).continuousAt.preimage_mem_nhds (by rw [mul_one]; exact hU)
  obtain ⟨i, hi⟩ := hb _ hV
  have hWo : IsOpen {g' : F | t i ⟨g', Subgroup.mem_top g'⟩ = t i ⟨g, Subgroup.mem_top g⟩} :=
    ((ht i).1.isOpen_fiber _).preimage (continuous_id.subtype_mk _)
  refine Filter.mem_map.2 (Filter.mem_of_superset (hWo.mem_nhds rfl) fun g' hg' => ?_)
  show f g' ∈ U
  have h1 : (f g' : G ⧸ N i) = (f g : G ⧸ N i) := by rw [hf, hf]; exact hg'
  have h2 := hi (QuotientGroup.eq.1 h1.symm)
  simp only [Set.mem_setOf_eq, mul_inv_cancel_left] at h2
  exact h2

theorem continuous_hom_ext_of_freeSystem {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {h : ℕ} (x : Fin h → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ h x)
    {ι : Type} (N : ι → Subgroup G) [∀ i, (N i).Normal] [∀ i, Finite (G ⧸ N i)]
    (hp : ∀ i, IsPGroup p (G ⧸ N i)) (ho : ∀ i, IsOpen (N i : Set G))
    (hsep : ∀ w : G, (∀ i, w ∈ N i) → w = 1) (f₁ f₂ : F →* G) (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (he : ∀ k, f₁ (x k) = f₂ (x k)) : f₁ = f₂ := by
  ext g
  have hi : ∀ i, (f₁ g : G ⧸ N i) = (f₂ g : G ⧸ N i) := by
    intro i
    have hu := (hx (G ⧸ N i) (hp i) (fun k => (f₂ (x k) : G ⧸ N i))).unique
      ⟨isLocallyConstant_mk_comp_of_continuous (N i) (ho i) f₁ h₁, fun k => by simp [he k]⟩
      ⟨isLocallyConstant_mk_comp_of_continuous (N i) (ho i) f₂ h₂, fun k => by simp⟩
    exact DFunLike.congr_fun hu ⟨g, Subgroup.mem_top g⟩
  have := hsep ((f₁ g)⁻¹ * f₂ g) fun i => QuotientGroup.eq.1 (hi i)
  rwa [inv_mul_eq_one] at this

theorem eq_one_of_mem_all_open_normal₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (w : G)
    (hw : ∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → w ∈ N) : w = 1 := by
  by_contra hne
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := w)) (by simpa [eq_comm] using hne)
  exact hH (hw H.toSubgroup H.isOpen' H.isNormal') rfl

theorem exists_open_normal_subset_of_mem_nhds {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, IsOpen (N : Set G) ∧ N.Normal ∧ (N : Set G) ⊆ U := by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.1 hU
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1V
  exact ⟨H.toSubgroup, H.isOpen', H.isNormal', hH.trans hVU⟩

theorem proP_quotient_finite_and_isPGroup {G : Type} [Group G] [TopologicalSpace G] (hG : ProP p G) (N : Subgroup G)
    (hN : IsOpen (N : Set G)) [N.Normal] : Finite (G ⧸ N) ∧ IsPGroup p (G ⧸ N) := by
  obtain ⟨n, hn⟩ := hG N hN inferInstance
  refine ⟨Nat.finite_of_card_ne_zero ?_, IsPGroup.of_card hn⟩
  change N.index ≠ 0
  rw [hn]
  exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem exists_continuous_endomorphism_of_freeSystem {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hF : ProP p F) {h : ℕ}
    (x : Fin h → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ h x) (y : Fin h → F) :
    ∃ ψ : F →* F, Continuous ψ ∧ ∀ k, ψ (x k) = y k := by
  let ι := {N : Subgroup F // IsOpen (N : Set F) ∧ N.Normal}
  have hn : ∀ i : ι, (i.1).Normal := fun i => i.2.2
  have : ∀ i : ι, Finite (F ⧸ i.1) := fun i => (proP_quotient_finite_and_isPGroup p hF i.1 i.2.1).1
  have : Nonempty ι := ⟨⟨⊤, by simp, inferInstance⟩⟩
  exact exists_continuous_hom_of_freeSystem p x hx (fun i : ι => i.1) (fun i => (proP_quotient_finite_and_isPGroup p hF i.1 i.2.1).2) (fun i => i.2.1)
    (fun i j => ⟨⟨i.1 ⊓ j.1, by rw [Subgroup.coe_inf]; exact i.2.1.inter j.2.1,
      Subgroup.normal_inf_normal _ _⟩, le_rfl⟩)
    (fun w hw => eq_one_of_mem_all_open_normal₂ w fun N hN hNn => hw ⟨N, hN, hNn⟩)
    (fun U hU => by
      obtain ⟨N, hN, hNn, hNU⟩ := exists_open_normal_subset_of_mem_nhds U hU
      exact ⟨⟨N, hN, hNn⟩, hNU⟩) y

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
