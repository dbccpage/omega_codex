import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

section
variable {X H : Type} [TopologicalSpace X] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [T2Space H]

omit [IsTopologicalGroup H] in
private theorem exists_right_inverse_of_bijOn_loops (φ : G X →ₜ* H) (S : Subgroup H) (a : X) (hφ : Set.BijOn φ (P a a) S) :
    ∃ j : S →ₜ* G X, ∀ h, j h ∈ P a a ∧ φ (j h) = h.1 := by
  have : CompactSpace (P a a) := isCompact_iff_compactSpace.1 (P.compact a a)
  let e : P a a ≃ (S : Set H) := hφ.equiv φ
  have he : Continuous e :=
    (φ.continuous.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous e.symm := (he.homeoOfEquivCompactToT2 (f := e)).symm.continuous
  have h1 : ∀ h : S, φ (e.symm h).1 = h.1 := fun h =>
    congrArg Subtype.val (e.apply_symm_apply h)
  refine ⟨⟨MonoidHom.mk' (fun h => (e.symm h).1) ?_, continuous_subtype_val.comp hc⟩,
    fun h => ⟨(e.symm h).2, h1 h⟩⟩
  intro x y
  refine hφ.injOn (e.symm _).2 (P.mul (e.symm x).2 (e.symm y).2) ?_
  rw [map_mul φ, h1, h1, h1]; rfl

omit [IsTopologicalGroup H] [T2Space H] in
private theorem map_mem_closed_subgroup_of_cls (φ : G X →ₜ* H) (S : Subgroup H) (hS : IsClosed (S : Set H))
    (h : ∀ x y (p : Path x y), φ (cls p) ∈ S) (g : G X) : φ g ∈ S := by
  refine K.hat_ind (S := {g | φ g ∈ S}) (hS.preimage φ.continuous) (fun u => ?_) g
  exact PresentedGroup.generated_by (pRel X) (S.comap (φ.toMonoidHom.comp Hat.of))
    (fun a => h _ _ a.2.2) u

omit [IsTopologicalGroup H] in
private theorem exists_groupoid_hom_lifting (r : G X →ₜ* H) (S : Subgroup H) (hS : IsClosed (S : Set H))
    (hr : ∀ a b, Set.BijOn r (P a b) S) (β : S →ₜ* H) (hi : Function.Injective β)
    (hβ : Set.range β = S) : ∃ B : G X →ₜ* G X, ∀ a b, Set.BijOn B (P a b) (P a b) ∧
      ∀ p ∈ P a b, ∀ h : S, h.1 = r p → r (B p) = β h := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a0⟩⟩
  · exact ⟨ContinuousMonoidHom.id _, fun a => isEmptyElim a⟩
  have hm : ∀ g, r g ∈ S := map_mem_closed_subgroup_of_cls r S hS fun x y p => (hr x y).mapsTo (cls_mem p)
  have hb : ∀ h, β h ∈ S := fun h => by
    have : β h ∈ Set.range β := ⟨_, rfl⟩
    rwa [hβ] at this
  let r' : G X →ₜ* S := ⟨r.toMonoidHom.codRestrict S hm, r.continuous.subtype_mk _⟩
  let β' : S →ₜ* S := ⟨β.toMonoidHom.codRestrict S hb, β.continuous.subtype_mk _⟩
  obtain ⟨j, hj⟩ := exists_right_inverse_of_bijOn_loops r S a0 (hr a0 a0)
  choose c hc hc1 using fun a => (hr a0 a).surjOn S.one_mem
  refine ⟨gauge (j.comp (β'.comp r')) c, fun a b => ?_⟩
  have h1 : ∀ p ∈ P a b, gauge (j.comp (β'.comp r')) c p ∈ P a b := fun p hp => by
    rw [gauge_P _ _ hp]
    exact P.mul (P.mul (hc b) (hj _).1) (P.inv (hc a))
  have h2 : ∀ p ∈ P a b, r (gauge (j.comp (β'.comp r')) c p) = β ⟨r p, hm p⟩ := fun p hp => by
    rw [gauge_P _ _ hp, map_mul, map_mul, map_inv, hc1, hc1, one_mul, inv_one, mul_one]
    exact (hj _).2
  refine ⟨⟨h1, fun p hp q hq e => ?_, fun q hq => ?_⟩, fun p hp h hh => ?_⟩
  · have := h2 p hp
    rw [e, h2 q hq] at this
    exact (hr a b).injOn hp hq (congrArg Subtype.val (hi this)).symm
  · have : r q ∈ Set.range β := by rw [hβ]; exact hm q
    obtain ⟨h, hh⟩ := this
    obtain ⟨p, hp, e⟩ := (hr a b).surjOn h.2
    refine ⟨p, hp, (hr a b).injOn (h1 p hp) hq ?_⟩
    rw [h2 p hp, ← hh]
    exact congrArg β (Subtype.ext e)
  · rw [h2 p hp]
    exact congrArg β (Subtype.ext hh.symm)
end

private theorem fg_symm_comp_fg {I J : Type} (e : J ≃ I) :
    (fg e.symm.toEmbedding).comp (fg e.toEmbedding) = ContinuousMap.id _ := by
  ext ⟨a⟩
  refine congrArg mk (Subtype.ext (funext fun i => ?_))
  exact congrArg a.1 (e.apply_symm_apply i)

private theorem gmap_forget_symm_forget {I J : Type} (e : J ≃ I) (g : G (M I)) :
    profinitePathMap (fg e.symm.toEmbedding) (profinitePathMap (fg e.toEmbedding) g) = g := by
  rw [← profinitePathMap_comp, fg_symm_comp_fg, gmap_id_apply]

private theorem gmap_forget_equiv_bijOn {I J : Type} (e : J ≃ I) (a b : M I) :
    Set.BijOn (profinitePathMap (fg e.toEmbedding)) (P a b) (P (fg e.toEmbedding a) (fg e.toEmbedding b)) := by
  refine ⟨fun p hp => P.map _ hp, fun p _ q _ h => ?_, fun q hq => ?_⟩
  · rw [← gmap_forget_symm_forget e p, h, gmap_forget_symm_forget]
  · have ha : ∀ a, fg e.symm.toEmbedding (fg e.toEmbedding a) = a := fun a =>
      DFunLike.congr_fun (fg_symm_comp_fg e) a
    have := P.map (fg e.symm.toEmbedding) hq
    rw [ha, ha] at this
    exact ⟨_, this, gmap_forget_symm_forget e.symm q⟩

private theorem braidRep_forget_equiv_conj {ρ : AuxiliaryTeichmullerType} {m : ProfiniteInt₃} {β : BraidAuxiliaryType} (hρ : ArtinModuliData ρ) (hβ : IsBraidAutomorphismSystem m β) (I : Type) :
    ∃ B : G (M I) →ₜ* G (M I), (∀ a b, Set.BijOn B (P a b) (P a b)) ∧
      ∀ (n : ℕ) (e : Fin (n + 1) ≃ I) (a : M I), ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a, ∀ h : AuxiliaryBraidTypeOfRank n,
        h.1 = ρ n (profinitePathMap (fg e.toEmbedding) g) →
        ρ n (profinitePathMap (fg e.toEmbedding) (B g)) = u * β n h * u⁻¹ := by
  by_cases hI : ∃ n, Nonempty (Fin (n + 1) ≃ I)
  swap
  · exact ⟨ContinuousMonoidHom.id _, fun a b => Set.bijOn_id _,
      fun n e => (hI ⟨n, ⟨e⟩⟩).elim⟩
  obtain ⟨n, ⟨e1⟩⟩ := hI
  obtain ⟨B, hB⟩ := exists_groupoid_hom_lifting ((ρ n).comp (profinitePathMap (fg e1.toEmbedding))) (AuxiliaryBraidTypeOfRank n)
    (Subgroup.isClosed_topologicalClosure _)
    (fun a b => (hρ.bij n _ _).comp (gmap_forget_equiv_bijOn e1 a b)) (β n) (hβ.inj n) (hβ.rng n)
  refine ⟨B, fun a b => (hB a b).1, fun n' e a => ?_⟩
  obtain rfl : n' = n := by
    have := Fin.equiv_iff_eq.1 ⟨e.trans e1.symm⟩
    omega
  have he : ∀ g, profinitePathMap (fg e.toEmbedding) g =
      profinitePathMap (fg (e.trans e1.symm).toEmbedding) (profinitePathMap (fg e1.toEmbedding) g) := fun g => by
    rw [← profinitePathMap_comp, ← fg_trans]
    congr 3
    ext i
    simp
  obtain ⟨b, hb⟩ := hρ.rel n' (e.trans e1.symm) (fg e1.toEmbedding a)
  obtain ⟨u, hu, hc⟩ := hβ.cj n' b
  refine ⟨u⁻¹, inv_mem hu, fun g hg h hh => ?_⟩
  have hg' := mem_Pi.1 hg
  have hy := P.map (fg e1.toEmbedding) hg'
  rw [he, hb _ (mem_Pi.2 hy)] at hh
  rw [he, hb _ (mem_Pi.2 (P.map _ ((hB a a).1.mapsTo hg'))),
    hc ⟨_, (hρ.bij n' _ _).mapsTo hy⟩ h hh,
    ← (hB a a).2 g hg' ⟨_, (hρ.bij n' _ _).mapsTo hy⟩ rfl]
  change _ = u⁻¹ * (u * b * ρ n' (profinitePathMap (fg e1.toEmbedding) (B g)) * (u * b)⁻¹) * u⁻¹⁻¹
  group

theorem braidTowerFact1_holds : BraidTowerFact1 := by
  intro ρ m β hρ hβ
  choose B h1 h2 using braidRep_forget_equiv_conj hρ hβ
  exact ⟨B, fun I _ => h1 I, h2⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
