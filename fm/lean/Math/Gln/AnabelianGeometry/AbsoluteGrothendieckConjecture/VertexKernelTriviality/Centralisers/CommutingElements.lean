import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.LiftingCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.CharacterLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.TwoGeneratorCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.OpenSubgroups

namespace AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] {l : ℕ} [Fact l.Prime]

theorem exists_open_surface_subgroup_over [T2Space F] {g : ℕ} {α β : Fin g → F} (hg : 2 ≤ g) (hP : ProfiniteSurfaceGroupLocal.PreAll α β (nil F))
    {A M : OpenSubgroup F} (hM : M ≤ A) {Q : Type} [Group Q] (q : (A : Subgroup F) →* Q)
    (hq : ∀ u : (A : Subgroup F), (u : F) ∈ M → q u = 1) (H : Subgroup Q) :
    ∃ (V : Subgroup F) (r : V →* H) (g1 : ℕ) (α1 β1 : Fin g1 → V), (M : Subgroup F) ≤ V ∧ IsLocallyConstant r ∧
      2 ≤ g1 ∧ ProfiniteSurfaceGroupLocal.PreAll α1 β1 (nil V) ∧ ∀ (u : (A : Subgroup F)) (h : q u ∈ H),
        ∃ hv : (u : F) ∈ V, r ⟨u, hv⟩ = ⟨q u, h⟩ := by
  let V : Subgroup F := (H.comap q).map (A : Subgroup F).subtype
  have hVA : V ≤ A := Subgroup.map_subtype_le _
  have hH : ∀ y : V, q ⟨y, hVA y.2⟩ ∈ H := by
    rintro ⟨_, u, hu, rfl⟩
    exact hu
  have hMV : (M : Subgroup F) ≤ V := fun y hy => ⟨⟨y, hM hy⟩, by
    show q _ ∈ H
    rw [hq _ hy]; exact H.one_mem, rfl⟩
  have hV : IsOpen (V : Set F) := Subgroup.isOpen_mono hMV M.isOpen
  obtain ⟨α1, β1, h1, -⟩ := openSubgroupIsSurfaceGroup_holds₂ F g α β V (by omega) hP hV
  refine ⟨V, (q.comp (Subgroup.inclusion hVA)).codRestrict H hH, _, α1, β1, hMV, ?_, two_le_index_mul_sub_one_add_one hV hg, h1,
    fun u h => ⟨⟨u, h, rfl⟩, rfl⟩⟩
  refine ProfiniteSurfaceGroupLocal.ProLQuotients.gr_lc_inv _ ((M : Subgroup F).subgroupOf V) (M.isOpen.preimage continuous_subtype_val)
    fun f n hn => ?_
  have h2 : (q.comp (Subgroup.inclusion hVA)).codRestrict H hH n = 1 := Subtype.ext (hq _ hn)
  rw [map_mul, h2, mul_one]

theorem exists_open_le_ker_of_isPGroup {N A M : OpenSubgroup F} (hA : Nle A N) (hM : Lam l N A M) {V : Subgroup F}
    (hMV : (M : Subgroup F) ≤ V) {P : Type} [Group P] [Finite P] (hP : IsPGroup l P) (s : V →* P)
    (hs : IsLocallyConstant s) :
    ∃ M' : OpenSubgroup F, Lam l N A M' ∧ M' ≤ M ∧ ∀ y : V, (y : F) ∈ M' → s y = 1 := by
  have hV : IsOpen (V : Set F) := Subgroup.isOpen_mono hMV M.isOpen
  have hK : IsOpen (((s.ker.map V.subtype : Subgroup F)) : Set F) := by
    rw [Subgroup.coe_map]
    refine hV.isOpenMap_subtype_val _ ?_
    have : ((s.ker : Subgroup V) : Set V) = s ⁻¹' {1} := by ext; simp
    rw [this]; exact hs.isOpen_fiber 1
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨M', hM', hle⟩ := exists_primePow_index_subgroup_le_of_pow_mem hA hM (s.ker.map V.subtype ⊓ (M : Subgroup F)) (hK.inter M.isOpen) inf_le_right b
    fun g hg => ⟨⟨⟨g, hMV hg⟩ ^ l ^ b, by
      show s _ = 1
      rw [map_pow, ← hb, pow_card_eq_one'], rfl⟩, M.toSubgroup.pow_mem hg _⟩
  refine ⟨M', hM', fun g hg => (hle hg).2, fun g hg => ?_⟩
  obtain ⟨g', h1, h2⟩ := (hle hg).1
  have : g' = g := Subtype.ext h2
  exact this ▸ h1

end

theorem commuting_elements_holds : Comm_Cut := by
  intro l _ F _ _ _ _ _ _ g α β N A M hg hP hA hM
  obtain ⟨Q, _, _, q, hQ, hq⟩ := exists_finite_isPGroup_quotient hA hM
  have key : ∀ t : Q × Q, ∃ M' : OpenSubgroup F, Lam l N A M' ∧ M' ≤ M ∧ ∀ c d : (A : Subgroup F), q c = t.1 →
      q d = t.2 → (c : F) * d * (c : F)⁻¹ * (d : F)⁻¹ ∈ M' → t.1 ∈ Subgroup.zpowers t.2 ∨ t.2 ∈ Subgroup.zpowers t.1 := by
    rintro ⟨a, b⟩
    by_cases h : a ∈ Subgroup.zpowers b ∨ b ∈ Subgroup.zpowers a
    · exact ⟨M, hM, le_rfl, fun _ _ _ _ _ => h⟩
    obtain ⟨H, ha, hb, χ, h1, h2⟩ := exists_character_pair_on_two_generators hQ a b (not_or.1 h).1 (not_or.1 h).2
    obtain ⟨V, r, g1, α1, β1, hMV, hr, hg1, hP1, hV⟩ := exists_open_surface_subgroup_over hg hP hM.2.1 q (fun u hu => (hq u).2 hu) H
    obtain ⟨ι, _, s, hs, hnc⟩ := exists_heisenberg_homs_not_commute (l := l) hg1 hP1
    choose f hf using fun i : ι => exists_open_le_ker_of_isPGroup hA hM hMV heisenberg_isPGroup (s i) (hs i)
    obtain ⟨M', hM', hle⟩ := levelRelation_lam_fin hA f fun t => (hf t).1
    refine ⟨M ⊓ M', levelRelation_lam_inf hA.1 le_rfl hA.1 hM hM', inf_le_left, fun c d hc hd hcd => ?_⟩
    dsimp only at hc hd
    subst hc hd
    obtain ⟨hc, h3⟩ := hV c ha
    obtain ⟨hd, h4⟩ := hV d hb
    obtain ⟨i, hi⟩ := hnc (χ.comp r) ⟨c, hc⟩ ⟨d, hd⟩ (hr.comp χ) (by rw [MonoidHom.comp_apply, h3, h1])
      (by rw [MonoidHom.comp_apply, h4, h2])
    have h5 := (hf i).2.2 (⟨c, hc⟩ * ⟨d, hd⟩ * ⟨c, hc⟩⁻¹ * ⟨d, hd⟩⁻¹) (hle i hcd.2)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h5
    exact absurd h5 hi
  choose f hf using key
  obtain ⟨M', hM', hle⟩ := levelRelation_lam_fin hA f fun t => (hf t).1
  have aux : ∀ c d : (A : Subgroup F), q c ∈ Subgroup.zpowers (q d) → ∃ i : ℤ, ((d : F) ^ i)⁻¹ * c ∈ M := by
    rintro c d ⟨i, hi⟩
    refine ⟨i, (hq ((d ^ i)⁻¹ * c)).1 ?_⟩
    rw [map_mul, map_inv, map_zpow, ← hi, inv_mul_cancel]
  refine ⟨M', hM', le_trans (hle (1, 1)) (hf _).2.1, fun c hc d hd hcd => ?_⟩
  exact ((hf (q ⟨c, hc⟩, q ⟨d, hd⟩)).2.2 ⟨c, hc⟩ ⟨d, hd⟩ rfl rfl (hle _ hcd)).imp (aux _ _) (aux _ _)

end AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
