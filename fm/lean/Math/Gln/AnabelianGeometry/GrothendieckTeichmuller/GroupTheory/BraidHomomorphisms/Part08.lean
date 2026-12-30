import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

private theorem gmap_mem_Pi {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} {g : G X} (h : g ∈ ProfiniteFundamentalGroup x) : profinitePathMap f g ∈ ProfiniteFundamentalGroup (f x) :=
  mem_Pi.2 (P.map f (mem_Pi.1 h))

private theorem eq_one_of_subsingleton_space {X : Type} [TopologicalSpace X] [Subsingleton X] (x : X) (g : G X) :
    g = 1 := by
  rw [← gmap_id_apply g]
  exact gmap_eq_one_of_const _ x (fun _ => Subsingleton.elim _ _) g

private theorem gmap_fg_trans {I J L : Type} (k : L ↪ J) (j : J ↪ I) (g : G (M I)) :
    profinitePathMap (fg (k.trans j)) g = profinitePathMap (fg k) (profinitePathMap (fg j) g) := by
  rw [fg_trans, profinitePathMap_comp]

private theorem fg_symm_comp_fg_eq_id {I J : Type} (e : J ≃ I) :
    (fg e.symm.toEmbedding).comp (fg e.toEmbedding) = ContinuousMap.id _ := by
  ext ⟨a⟩
  refine congrArg mk (Subtype.ext (funext fun i => ?_))
  exact congrArg a.1 (e.apply_symm_apply i)

private theorem gmap_fg_symm_gmap_fg {I J : Type} (e : J ≃ I) (g : G (M I)) :
    profinitePathMap (fg e.symm.toEmbedding) (profinitePathMap (fg e.toEmbedding) g) = g := by
  rw [← profinitePathMap_comp, fg_symm_comp_fg_eq_id, gmap_id_apply]

private theorem apply_mem_PQ_of_mem_Pi {ρ : AuxiliaryTeichmullerType} (hρ : ArtinModuliData ρ) {n : ℕ} {a : M (Fin (n + 1))}
    {g : G (M (Fin (n + 1)))} (h : g ∈ ProfiniteFundamentalGroup a) : ρ n g ∈ AuxiliaryBraidTypeOfRank n :=
  (hρ.bij n a a).mapsTo (mem_Pi.1 h)

private theorem family_map_mem_loops {B : Fam} (hB : FamilyBraidCondition B) {I : Type} [Finite I] {a : M I} {g : G (M I)}
    (h : g ∈ ProfiniteFundamentalGroup a) : B I g ∈ ProfiniteFundamentalGroup a :=
  mem_Pi.2 ((hB I a a).mapsTo (mem_Pi.1 h))

private theorem ErE_of_ArtM {ρ : AuxiliaryTeichmullerType} (hρ : ArtinModuliData ρ) : ErE := by
  intro n g hg
  obtain ⟨g', hg', rfl⟩ := (hρ.bij (n + 1) (mk (e0 _)) (mk (e0 _))).surjOn hg
  obtain ⟨u, hu, h⟩ := hρ.forgetAux n (mk (e0 _))
  have h1 := mem_Pi.2 hg'
  exact ⟨_, mul_mem (mul_mem hu (apply_mem_PQ_of_mem_Pi hρ (gmap_mem_Pi _ h1))) (inv_mem hu), h g' h1⟩

private def linkAlongEmbedding (ρ : AuxiliaryTeichmullerType) (β : BraidAuxiliaryType) (B : Fam) {I : Type} {n : ℕ} (k : Fin (n + 1) ↪ I) : Prop :=
  ∀ a : M I, ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a, ∀ h : AuxiliaryBraidTypeOfRank n,
    h.1 = ρ n (profinitePathMap (fg k) g) → ρ n (profinitePathMap (fg k) (B I g)) = u * β n h * u⁻¹

private theorem linkAlongEmbedding_castSucc (eru : ErU) {ρ : AuxiliaryTeichmullerType} {m : ProfiniteInt₃} {β : BraidAuxiliaryType} {B : Fam} (hρ : ArtinModuliData ρ)
    (hβ : IsBraidAutomorphismSystem m β) (hB : FamilyBraidCondition B) {I : Type} [Finite I] {n : ℕ} (k : Fin (n + 2) ↪ I)
    (hk : linkAlongEmbedding ρ β B k) : linkAlongEmbedding ρ β B (Fin.castSuccEmb.trans k) := by
  intro a
  obtain ⟨u1, hu1, h1⟩ := hρ.forgetAux n (fg k a)
  obtain ⟨u2, hu2, h2⟩ := hk a
  obtain ⟨u4, hu4, h4⟩ := hβ.forgetAux n
  obtain ⟨w, hw, hw2⟩ := ErE_of_ArtM hρ n u2 hu2
  have hb : β n ⟨u1, hu1⟩ ∈ AuxiliaryBraidTypeOfRank n := by
    have : β n ⟨u1, hu1⟩ ∈ Set.range (β n) := ⟨_, rfl⟩
    rwa [hβ.rng n] at this
  refine ⟨u1⁻¹ * w * u4 * β n ⟨u1, hu1⟩,
    mul_mem (mul_mem (mul_mem (inv_mem hu1) hw) hu4) hb, fun g hg h hh => ?_⟩
  rw [gmap_fg_trans] at hh ⊢
  have hy := gmap_mem_Pi (fg k) hg
  have hy' := gmap_mem_Pi (fg k) (family_map_mem_loops hB hg)
  have p1 := h1 _ hy
  have p2 := h1 _ hy'
  rw [← hh] at p1
  have p3 := h4 ⟨_, apply_mem_PQ_of_mem_Pi hρ hy⟩ (⟨u1, hu1⟩ * h * (⟨u1, hu1⟩ : AuxiliaryBraidTypeOfRank n)⁻¹) p1
  rw [h2 g hg ⟨_, apply_mem_PQ_of_mem_Pi hρ hy⟩ rfl] at p2
  have p4 := mul_mem (inv_mem p2) (mul_mem (mul_mem hw2 p3) (inv_mem hw2))
  simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel] at p4
  have p5 := eru n _ p4
  rw [inv_mul_eq_one, map_mul, map_mul, map_inv] at p5
  generalize ρ n (profinitePathMap (fg Fin.castSuccEmb) (profinitePathMap (fg k) (B I g))) = x at p5 ⊢
  calc x = u1⁻¹ * (u1 * x * u1⁻¹) * u1 := by group
    _ = _ := by rw [p5]; group

private theorem linkAlongEmbedding_of_link (eru : ErU) {ρ : AuxiliaryTeichmullerType} {m : ProfiniteInt₃} {β : BraidAuxiliaryType} {B : Fam} (hρ : ArtinModuliData ρ)
    (hβ : IsBraidAutomorphismSystem m β) (hB : FamilyBraidCondition B) (hl : Link ρ β B) {I : Type} [Finite I] (d : ℕ) :
    ∀ (n : ℕ) (k : Fin (n + 1) ↪ I), Nat.card I = n + 1 + d → linkAlongEmbedding ρ β B k := by
  induction d with
  | zero =>
    intro n k hc
    have hb : Function.Bijective k :=
      k.injective.bijective_of_nat_card_le (by simp [hc])
    exact hl I n (Equiv.ofBijective k hb)
  | succ d ih =>
    intro n k hc
    have hs : ¬ Function.Surjective k := fun hs => by
      have := Nat.card_le_card_of_surjective k hs
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
      omega
    obtain ⟨x, hx⟩ := not_forall.1 hs
    let k' : Fin (n + 2) ↪ I := ⟨Fin.snoc (α := fun _ => I) k x,
      Fin.snoc_injective_of_injective k.injective hx⟩
    have e : k = Fin.castSuccEmb.trans k' := by
      ext i
      simp [k']
    rw [e]
    exact linkAlongEmbedding_castSucc eru hρ hβ hB k' (ih (n + 1) k' (by omega))

theorem braidTowerFact2_holds : BraidTowerFact2 := by
  intro eru ρ m β B hρ hβ hB hl I J _ j a
  have : Finite J := Finite.of_injective j j.injective
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have : Subsingleton (M J) := Quotient.instSubsingletonQuotient _
    exact ⟨1, one_mem _, fun g _ => (eq_one_of_subsingleton_space (fg j a) _).trans (eq_one_of_subsingleton_space (fg j a) _).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.card J = n + 1 := ⟨Nat.card J - 1, by
    have := Nat.card_pos (α := J); omega⟩
  let e : Fin (n + 1) ≃ J := (Finite.equivFinOfCardEq hn).symm
  have hle := Nat.card_le_card_of_injective j j.injective
  obtain ⟨u, hu, h1⟩ := linkAlongEmbedding_of_link eru hρ hβ hB hl (Nat.card I - (n + 1)) n
    (e.toEmbedding.trans j) (by omega) a
  obtain ⟨v, hv, h2⟩ := hl J n e (fg j a)
  obtain ⟨c, hc, hc'⟩ := (hρ.bij n (fg e.toEmbedding (fg j a)) (fg e.toEmbedding (fg j a))).surjOn
    (mul_mem hu (inv_mem hv))
  have hc2 : profinitePathMap (fg e.symm.toEmbedding) c ∈ ProfiniteFundamentalGroup (fg j a) := by
    have := gmap_mem_Pi (fg e.symm.toEmbedding) (mem_Pi.2 hc)
    rwa [← ContinuousMap.comp_apply, fg_symm_comp_fg_eq_id] at this
  refine ⟨_, hc2, fun g hg => ?_⟩
  have hy := gmap_mem_Pi (fg j) hg
  have hz := apply_mem_PQ_of_mem_Pi hρ (gmap_mem_Pi (fg e.toEmbedding) hy)
  have q1 := h1 g hg ⟨_, hz⟩ (by rw [gmap_fg_trans])
  have q2 := h2 _ hy ⟨_, hz⟩ rfl
  rw [gmap_fg_trans] at q1
  have q3 : profinitePathMap (fg e.toEmbedding) (profinitePathMap (fg j) (B I g)) =
      c * profinitePathMap (fg e.toEmbedding) (B J (profinitePathMap (fg j) g)) * c⁻¹ := by
    refine (hρ.bij n _ _).injOn (mem_Pi.1 (gmap_mem_Pi _ (gmap_mem_Pi _ (family_map_mem_loops hB hg))))
      (P.mul (P.mul hc (mem_Pi.1 (gmap_mem_Pi _ (family_map_mem_loops hB hy)))) (P.inv hc)) ?_
    rw [map_mul, map_mul, map_inv, q1, q2, hc']
    group
  have q4 := congrArg (profinitePathMap (fg e.symm.toEmbedding)) q3
  rwa [map_mul, map_mul, map_inv, gmap_fg_symm_gmap_fg, gmap_fg_symm_gmap_fg] at q4

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
