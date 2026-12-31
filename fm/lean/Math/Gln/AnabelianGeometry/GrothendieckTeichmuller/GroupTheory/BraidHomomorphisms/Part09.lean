import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

private theorem G_eq_one_of_subsingleton {X : Type} [TopologicalSpace X] [Subsingleton X] (x0 : X) (g : G X) :
    g = 1 := by
  rw [← gmap_id_apply g]
  exact gmap_eq_one_of_const _ x0 (fun _ => Subsingleton.elim _ _) g

private theorem fg_symm_comp_fg_equiv {I J : Type} (e : J ≃ I) :
    (fg e.symm.toEmbedding).comp (fg e.toEmbedding) = ContinuousMap.id (M I) := by
  ext x
  refine Quotient.inductionOn x (fun c => ?_)
  change Quotient.mk (affineSetoid I) (forgetConfiguration e.symm.toEmbedding (forgetConfiguration e.toEmbedding c)) = Quotient.mk (affineSetoid I) c
  congr 1
  exact Subtype.ext (funext fun i => by simp [forgetConfiguration])

private theorem gmap_fg_symm_apply_apply {I J : Type} (e : J ≃ I) (g : G (M I)) :
    profinitePathMap (fg e.symm.toEmbedding) (profinitePathMap (fg e.toEmbedding) g) = g := by
  rw [← profinitePathMap_comp, fg_symm_comp_fg_equiv, gmap_id_apply]

private theorem fg_symm_apply_apply {I J : Type} (e : J ≃ I) (a : M I) :
    fg e.symm.toEmbedding (fg e.toEmbedding a) = a := by
  have h := congrArg (fun f : C(M I, M I) => f a) (fg_symm_comp_fg_equiv e)
  exact h

private theorem bijOn_gmap_fg_equiv {I J : Type} (e : J ≃ I) (a b : M I) :
    Set.BijOn (profinitePathMap (fg e.toEmbedding)) (P a b)
      (P (fg e.toEmbedding a) (fg e.toEmbedding b)) := by
  refine ⟨fun x hx => P.map _ hx, fun x _ y _ hxy => ?_, fun y hy => ?_⟩
  · rw [← gmap_fg_symm_apply_apply e x, ← gmap_fg_symm_apply_apply e y, hxy]
  · refine ⟨profinitePathMap (fg e.symm.toEmbedding) y, ?_, ?_⟩
    · have h := P.map (fg e.symm.toEmbedding) hy
      rwa [fg_symm_apply_apply, fg_symm_apply_apply] at h
    · have h := gmap_fg_symm_apply_apply e.symm y
      simpa using h

private theorem isT_preimage_gmap_fg {I J : Type} (e : J ≃ I) (A : Set I) (a : M I) (g : G (M I))
    (h : IsClusterTwist A a g) : IsClusterTwist (e ⁻¹' A) (fg e.toEmbedding a) (profinitePathMap (fg e.toEmbedding) g) := by
  obtain ⟨b, γ, ⟨z, r, h1, h2, h3⟩, t, ht, rfl⟩ := h
  have hc : profinitePathMap (fg e.toEmbedding) (profinitePathMap mk (cls γ)) =
      profinitePathMap mk (cls (γ.map (forgetConfiguration e.toEmbedding).continuous)) := by
    simp only [gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => rfl
  refine ⟨forgetConfiguration e.toEmbedding b, γ.map (forgetConfiguration e.toEmbedding).continuous,
    ⟨z, r, fun i hi => h1 _ hi, fun i hi => h2 _ hi,
      fun s => ⟨fun i hi => (h3 s).1 _ hi, fun i hi => (h3 s).2 _ hi⟩⟩,
    profinitePathMap (fg e.toEmbedding) t, by exact P.map (fg e.toEmbedding) ht, ?_⟩
  rw [map_mul, map_mul, map_inv, hc]

private theorem mem_Pi_of_IsT {I : Type} {A : Set I} {a : M I} {g : G (M I)} (h : IsClusterTwist A a g) :
    g ∈ ProfiniteFundamentalGroup a := by
  obtain ⟨b, γ, -, t, ht, rfl⟩ := h
  exact mem_Pi.2 (P.mul (P.mul ht (P.map mk (cls_mem γ))) (P.inv ht))

private theorem normal_PQ (n : ℕ) : (AuxiliaryBraidTypeOfRank n).Normal := by
  exact Subgroup.is_normal_topologicalClosure _

theorem braidTowerFact3_holds : BraidTowerFact3 := by
  intro ρ m β B hρ hβ hB hl I _ A a g hg
  have hgP : g ∈ ProfiniteFundamentalGroup a := mem_Pi_of_IsT hg
  have hPiC : IsClosed ((ProfiniteFundamentalGroup a : Subgroup (G (M I))) : Set (G (M I))) :=
    Subgroup.isClosed_topologicalClosure _
  have hlpPi : lp g m ∈ ProfiniteFundamentalGroup a :=
    mul_mem (mul_mem (PadicSections.GrothendieckTeichmullerTheory.K.profinitePow_mem_of_isClosed _ hPiC hgP m) (PadicSections.GrothendieckTeichmullerTheory.K.profinitePow_mem_of_isClosed _ hPiC hgP m)) hgP
  rcases isEmpty_or_nonempty I with hI | hI
  · have : Subsingleton (M I) := by
      have : Subsingleton (PlaneConfiguration I) :=
        ⟨fun x y => Subtype.ext (funext fun i => (hI.false i).elim)⟩
      exact ⟨fun x y => Quotient.inductionOn₂ x y fun p q => congrArg _ (Subsingleton.elim p q)⟩
    exact ⟨1, one_mem _, (G_eq_one_of_subsingleton a _).trans (G_eq_one_of_subsingleton a _).symm⟩
  · obtain ⟨n, hn⟩ : ∃ n, Nat.card I = n + 1 :=
      ⟨Nat.card I - 1, by have := Nat.card_pos (α := I); omega⟩
    obtain ⟨e⟩ : Nonempty (Fin (n + 1) ≃ I) := ⟨(finCongr hn.symm).trans (Finite.equivFin I).symm⟩
    have hgP' : g ∈ P a a := mem_Pi.1 hgP
    have bijc : Set.BijOn (⇑(ρ n) ∘ ⇑(profinitePathMap (fg e.toEmbedding))) (P a a) (AuxiliaryBraidTypeOfRank n) :=
      (hρ.bij n _ _).comp (bijOn_gmap_fg_equiv e a a)
    have hg'Q : ρ n (profinitePathMap (fg e.toEmbedding) g) ∈ AuxiliaryBraidTypeOfRank n := bijc.mapsTo hgP'
    obtain ⟨b, hb⟩ := isConj_iff.1 (hρ.tw n _ _ _ (isT_preimage_gmap_fg e A a g hg))
    have hk : (e ⁻¹' A).ncard ≤ n + 1 := (Set.ncard_le_card _).trans (by simp)
    have hN := normal_PQ n
    have homQ : om (sq n) (e ⁻¹' A).ncard ∈ AuxiliaryBraidTypeOfRank n := by
      have h := hN.conj_mem _ hg'Q b⁻¹
      rw [← hb] at h
      have h' : b⁻¹ * (b * om (sq n) (e ⁻¹' A).ncard * b⁻¹) * b⁻¹⁻¹ =
          om (sq n) (e ⁻¹' A).ncard := by group
      rwa [h'] at h
    obtain ⟨u, huQ, hu⟩ := hl I n e a
    obtain ⟨u5, hu5Q, hu5⟩ := hβ.tw n _ hk
    obtain ⟨u6, hu6Q, hu6⟩ := hβ.cj n b
    have h1 := hu g hgP ⟨_, hg'Q⟩ rfl
    have h5 := hu5 ⟨_, homQ⟩ rfl
    have h6 := hu6 ⟨_, homQ⟩ ⟨_, hg'Q⟩ hb.symm
    have hlp : lp (ρ n (profinitePathMap (fg e.toEmbedding) g)) m = ρ n (profinitePathMap (fg e.toEmbedding) (lp g m)) :=
      (PadicSections.GrothendieckTeichmullerTheory.K.lp_map ((ρ n).comp (profinitePathMap (fg e.toEmbedding))) g m).symm
    have hlo : lp (om (sq n) (e ⁻¹' A).ncard) m =
        b⁻¹ * lp (ρ n (profinitePathMap (fg e.toEmbedding) g)) m * b := by
      rw [← hb, PadicSections.GrothendieckTeichmullerTheory.K.lp_conj]; group
    have hYQ : u * (u6 * (b * u5 * b⁻¹)) ∈ AuxiliaryBraidTypeOfRank n :=
      mul_mem huQ (mul_mem hu6Q (hN.conj_mem _ hu5Q b))
    have hmain : ρ n (profinitePathMap (fg e.toEmbedding) (B I g)) =
        (u * (u6 * (b * u5 * b⁻¹))) * ρ n (profinitePathMap (fg e.toEmbedding) (lp g m)) *
          (u * (u6 * (b * u5 * b⁻¹)))⁻¹ := by
      rw [h1, h6, h5]
      dsimp only
      rw [hlo, hlp]
      group
    obtain ⟨c, hcP, hcY⟩ := bijc.surjOn hYQ
    refine ⟨c, mem_Pi.2 hcP, ?_⟩
    have hc' : c ∈ ProfiniteFundamentalGroup a := mem_Pi.2 hcP
    refine bijc.injOn ((hB I a a).mapsTo hgP')
      (mem_Pi.1 (mul_mem (mul_mem hc' hlpPi) (inv_mem hc'))) ?_
    simp only [Function.comp_apply, map_mul, map_inv] at hcY ⊢
    rw [hmain, hcY]

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
