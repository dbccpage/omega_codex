import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockHolonomy.EdgeRelation

namespace AbsoluteGrothendieck.HolonomyTower.Holo
open Pointwise

theorem subgroup_smul_edgeBlock {G X Ω : Type} [Group G] [MulAction G X] [MulAction G Ω] (ed : X → Ω → Prop)
    (hinv : ∀ (g : G) x y, ed (g • x) (g • y) ↔ ed x y) (G0 : Subgroup G) (u : G0) (x : X) :
    u • edgeBlock ed x = edgeBlock ed ((u : G) • x) := by
  rw [← Set.image_smul]; exact image_smul_edgeBlock ed hinv (u : G) x

theorem ho_exists_block {G X Ω : Type} [Group G] [Finite X] [MulAction G X] [MulAction G Ω]
    (ed : X → Ω → Prop) (p : ℕ) (G0 : Subgroup G) (ν : Set X → ℕ)
    (hinv : ∀ (g : G) x y, ed (g • x) (g • y) ↔ ed x y)
    (hnu : ∀ g ∈ G0, ∀ S, IsUnionOfBlocks ed S → ν ((fun x => g • x) '' S) = ν S)
    (hadd : ∀ S S', IsUnionOfBlocks ed S → IsUnionOfBlocks ed S' → Disjoint S S' → ν (S ∪ S') = ν S + ν S')
    (hp : ¬ p ∣ ν Set.univ) : ∃ x : X, ¬ p ∣ (MulAction.orbit G0 (edgeBlock ed x)).ncard := by
  by_contra hall
  push Not at hall
  apply hp
  have key : ∀ N : ℕ, ∀ S : Set X, S.ncard = N → IsUnionOfBlocks ed S → (∀ g ∈ G0, ∀ x ∈ S, g • x ∈ S) →
      p ∣ ν S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro S hN hS hst
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [ho_nu_empty ed ν hadd]; exact dvd_zero p
      · classical
        have hfin : (MulAction.orbit G0 (edgeBlock ed x)).Finite := Set.toFinite _
        set F := hfin.toFinset with hF
        set O : Set X := ⋃ t ∈ F, t with hO
        have memF : ∀ t, t ∈ F ↔ ∃ u : G0, t = edgeBlock ed ((u : G) • x) := by
          intro t
          rw [hF, Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
          constructor
          · rintro ⟨u, rfl⟩; exact ⟨u, subgroup_smul_edgeBlock ed hinv G0 u x⟩
          · rintro ⟨u, rfl⟩; exact ⟨u, subgroup_smul_edgeBlock ed hinv G0 u x⟩
        have memO : ∀ w, w ∈ O ↔ ∃ u : G0, w ∈ edgeBlock ed ((u : G) • x) := by
          intro w
          simp only [hO, Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨t, ht, hw⟩
            obtain ⟨u, rfl⟩ := (memF t).1 ht
            exact ⟨u, hw⟩
          · rintro ⟨u, hw⟩; exact ⟨_, (memF _).2 ⟨u, rfl⟩, hw⟩
        have hxO : x ∈ O := (memO x).2 ⟨1, by simpa using mem_edgeBlock_self ed x⟩
        have hOS : O ⊆ S := by
          intro w hw
          obtain ⟨u, hu⟩ := (memO w).1 hw
          exact edgeBlock_subset_of_isUnionOfBlocks ed hS (hst u u.2 x hx) hu
        have hclF : ∀ t ∈ F, IsUnionOfBlocks ed t := by
          intro t ht
          obtain ⟨u, rfl⟩ := (memF t).1 ht
          exact isUnionOfBlocks_edgeBlock ed _
        have hclO : IsUnionOfBlocks ed O := ho_cl_biUnion ed F hclF
        have hclD : IsUnionOfBlocks ed (S \ O) := by
          intro w hw w' y h1 h2
          refine ⟨hS w hw.1 w' y h1 h2, fun hw' => hw.2 ?_⟩
          obtain ⟨u, hu⟩ := (memO w').1 hw'
          exact (memO w).2 ⟨u, isUnionOfBlocks_edgeBlock ed _ w' hu w y h2 h1⟩
        have hstD : ∀ g ∈ G0, ∀ w ∈ S \ O, g • w ∈ S \ O := by
          intro g hg w hw
          refine ⟨hst g hg w hw.1, fun hgw => hw.2 ?_⟩
          obtain ⟨u, hu⟩ := (memO (g • w)).1 hgw
          have := ho_eqv_smul ed hinv g⁻¹ hu
          rw [inv_smul_smul, ← mul_smul] at this
          exact (memO w).2 ⟨⟨g⁻¹ * u, G0.mul_mem (G0.inv_mem hg) u.2⟩, this⟩
        have hνO : ν O = F.card * ν (edgeBlock ed x) := by
          refine ho_nu_sum ed ν hadd _ F (fun t ht => ⟨hclF t ht, ?_⟩) ?_
          · obtain ⟨u, rfl⟩ := (memF t).1 ht
            rw [← image_smul_edgeBlock ed hinv]
            exact hnu u u.2 _ (isUnionOfBlocks_edgeBlock ed x)
          · intro t ht t' ht' hne
            obtain ⟨u, rfl⟩ := (memF t).1 ht
            obtain ⟨u', rfl⟩ := (memF t').1 ht'
            refine Set.disjoint_left.2 (fun z hz hz' => hne ?_)
            rw [← edgeBlock_eq_of_mem ed hz, ← edgeBlock_eq_of_mem ed hz']
        have hcard : F.card = (MulAction.orbit G0 (edgeBlock ed x)).ncard :=
          (Set.ncard_eq_toFinset_card _ hfin).symm
        have hlt : (S \ O).ncard < N := by
          rw [← hN]
          exact Set.ncard_lt_ncard (Set.sdiff_subset.ssubset_of_not_subset (fun h => (h hx).2 hxO))
        have hsplit : S = O ∪ (S \ O) := (Set.union_sdiff_cancel hOS).symm
        rw [hsplit, hadd _ _ hclO hclD Set.disjoint_sdiff_right, hνO, hcard]
        exact dvd_add (dvd_mul_of_dvd_left (hall x) _) (ih _ hlt _ rfl hclD hstD)
  exact key _ Set.univ rfl (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

end AbsoluteGrothendieck.HolonomyTower.Holo
