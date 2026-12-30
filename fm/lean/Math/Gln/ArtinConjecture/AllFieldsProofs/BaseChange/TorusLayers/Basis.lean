import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.Procyclic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorusHomComponents
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {ψ ξ : F.G → ℤ_[p]}

theorem two_gen (v : F.Prime) (hv : v.place.IsDeep F.G) :
    ∃ a b : v.H, ∀ P : Subgroup v.H, IsClosed (P : Set v.H) → a ∈ P → b ∈ P → P = ⊤ := by
  obtain ⟨⟨w, τ, φ⟩, rfl : w = v.place, hq⟩ := Place.IsMoving.exists_marked hv.1 F.K
  have hτ : τ ∈ v.D := ⟨v.place.I_le_D hq.isTau.1.1, hq.isTau.1.2⟩
  have hφ : φ ∈ v.D := ⟨hq.isFrob.mem_D, hq.isFrob.1⟩
  refine ⟨toCl _ _ ⟨τ, hτ⟩, toCl _ _ ⟨φ, hφ⟩, fun P hP h1 h2 => ?_⟩
  let M : Subgroup (𝔾 p) := (P.comap (toCl v.D Set.univ).toMonoidHom).map v.D.subtype
  have hM : IsClosed (M : Set (𝔾 p)) :=
    (IsClosed.isClosedEmbedding_subtypeVal ((Place.isClosed_D _).inter F.K.isClosed)).isClosedMap _
      (hP.preimage (toCl v.D Set.univ).continuous)
  have hle := hq.D_le hM ⟨⟨τ, hτ⟩, h1, rfl⟩ ⟨⟨φ, hφ⟩, h2, rfl⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := toCl_surjective _ _ x
  obtain ⟨a', ha', e⟩ := hle (show (a : 𝔾 p) ∈ v.place.D ⊓ F.K.toSubgroup from a.2)
  rwa [show a = a' from Subtype.ext e.symm]

theorem local_basis (h : IsTwin S ψ ξ) (v : S.primes) (hd : v.1.place.IsDeep F.G) (hv : ¬ Van ψ v.1.place) :
    ∃ k : F.G, ↑k ∈ v.1.place.D ∧ ψ k = 0 ∧ ∀ (P : Subgroup v.1.H), IsClosed (P : Set v.1.H) → S.proj v (S.loc v.1.place k) ∈ P →
      ∀ x : S.H, (comp S ψ v x = 0 → S.proj v x ∈ P) ∧
        ∀ y : S.H, comp S ψ v y = 1 → S.proj v y ∈ P → S.proj v x ∈ P := by
  obtain ⟨f, hf⟩ := exists_compHom h.hom v
  let f' : v.1.H →* Multiplicative ℤ_[p] := f.comp (S.incl v.1).toMonoidHom
  have hf' : ∀ x : S.H, (f' (S.proj v x)).toAdd = comp S ψ v x := fun x => by
    show (f (S.incl v.1 (S.proj v x))).toAdd = _
    rw [hf, comp_congr v (Lev.proj_incl S v _)]
  have hsurj : Function.Surjective f' := fun c => by
    obtain ⟨g, h1, h2, -⟩ := h.onto _ (S.mem_primes.1 v.2) hv c.toAdd 0
    refine ⟨S.proj v (S.loc v.1.place g), Multiplicative.toAdd.injective ?_⟩
    rw [hf', comp_loc_self h.hom v (F.prime_place _).symm h1, h2]
  obtain ⟨a, b, hab⟩ := two_gen v.1 hd
  obtain ⟨k, hk0, hk⟩ := exists_kernel_gen f' hsurj a b hab
  obtain ⟨c, hc, e⟩ := exists_rep v (S.incl v.1 k)
  rw [Lev.proj_incl] at e
  refine ⟨c, hc, ?_, fun P hP hkP x => ?_⟩
  · rw [← comp_loc_self h.hom v (F.prime_place _).symm hc, ← hf', ← e, hk0]
  rw [← e] at hkP
  refine ⟨fun h0 => hk _ (by rw [hf', h0]) P hP hkP, fun y hy hyP => ?_⟩
  obtain ⟨q, hq, eq⟩ := exists_of_unit f' P hP hyP (by rw [hf', hy]; exact isUnit_one) (comp S ψ v x)
  have hdiv : S.proj v x / q ∈ P := hk _ (by rw [map_div, toAdd_div, hf', eq, sub_self]) P hP hkP
  simpa using P.mul_mem hdiv hq

open Classical in
theorem lam_basis (h : IsTwin S ψ ξ) (w₀ : Place p) (N : ℕ) : ∃ t : Fin ((N + 1) * inertRank S ψ + 1) → S.Tor (N + 1),
    (Subgroup.closure (Set.range t)).topologicalClosure = (Subgroup.closure (lam S ψ w₀ N)).topologicalClosure := by
  let V := S.primes.filter fun v => v.place.IsDeep F.G ∧ ¬ Van ψ v.place
  have hV : ∀ u : V, u.1 ∈ S.primes ∧ u.1.place.IsDeep F.G ∧ ¬ Van ψ u.1.place := fun u => Finset.mem_filter.1 u.2
  have card : Fintype.card (Option (Fin (N + 1) × V)) = (N + 1) * inertRank S ψ + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    simp only [inertRank, V]
  choose k hkD hk0 hkgen using fun u : V => local_basis h ⟨u.1, (hV u).1⟩ (hV u).2.1 (hV u).2.2
  obtain ⟨c, hc⟩ : ∃ c : S.Tor (N + 1), (c = 1 ∨ c ∈ lam S ψ w₀ N) ∧ (w₀ ∈ S → w₀.IsDeep F.G → ¬ Van ψ w₀ →
      ∃ g : F.G, ↑g ∈ w₀.D ∧ ψ g = 1 ∧ c = S.emb 0 (S.loc w₀ g)) := by
    by_cases H : w₀ ∈ S ∧ w₀.IsDeep F.G ∧ ¬ Van ψ w₀
    · obtain ⟨g, h1, h2, -⟩ := h.onto w₀ H.1 H.2.2 1 0
      exact ⟨_, .inr ⟨0, w₀, g, rfl, H.2.1, H.2.2, .inr ⟨rfl, rfl⟩⟩, fun _ _ _ => ⟨g, h1, h2, rfl⟩⟩
    · exact ⟨1, .inl rfl, fun a b c => (H ⟨a, b, c⟩).elim⟩
  let t : Option (Fin (N + 1) × V) → S.Tor (N + 1) := fun o => o.elim c fun x => S.emb x.1 (S.loc x.2.1.place (k x.2))
  refine ⟨t ∘ (Fintype.equivFinOfCardEq card).symm, ?_⟩
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  refine le_antisymm (Subgroup.topologicalClosure_mono ((Subgroup.closure_le _).2 ?_))
    (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (Subgroup.isClosed_topologicalClosure _))
  · rintro _ ⟨_ | ⟨i, u⟩, rfl⟩
    · rcases hc.1 with e | e
      · show c ∈ Subgroup.closure _; rw [e]; exact one_mem _
      · exact Subgroup.subset_closure e
    · exact Subgroup.subset_closure ⟨i, _, k u, rfl, (hV u).2.1, (hV u).2.2, .inl (hk0 u)⟩
  · rintro _ ⟨i, w, g, rfl, hd, hv, hg⟩
    by_cases hw : w ∈ S
    · by_cases hgD : (g : 𝔾 p) ∈ w.D
      · have hu : F.prime w ∈ V := Finset.mem_filter.2
          ⟨S.prime_mem_primes.2 hw, (deep_place_iff w).2 hd, fun k => hv ((van_place_iff h.hom w).1 k)⟩
        let u : V := ⟨_, hu⟩
        let v : S.primes := ⟨F.prime w, (hV u).1⟩
        let P := ((Subgroup.closure (Set.range t)).topologicalClosure).comap
          ((S.emb i).toMonoidHom.comp (S.incl v.1).toMonoidHom)
        have hP : IsClosed (P : Set v.1.H) :=
          (Subgroup.isClosed_topologicalClosure _).preimage ((S.emb i).continuous.comp (S.incl v.1).continuous)
        have hin : ∀ {w' : Place p} {a : 𝔾 p}, F.prime w' = v.1 → S.incl v.1 (S.proj v (S.loc w' a)) = S.loc w' a := by
          intro w' a e
          rw [← part_singleton]
          refine S.ext_proj fun z => ?_
          rw [Lev.proj_part]
          split_ifs with hz
          · rfl
          · exact (proj_loc_of_ne z fun k => hz (Subtype.ext (k.trans e))).symm
        have mem : ∀ {w' : Place p} {a : 𝔾 p}, F.prime w' = v.1 →
            (S.proj v (S.loc w' a) ∈ P ↔ S.emb i (S.loc w' a) ∈ (Subgroup.closure (Set.range t)).topologicalClosure) := by
          intro w' a e
          show S.emb i (S.incl v.1 (S.proj v (S.loc w' a))) ∈ (Subgroup.closure (Set.range t)).topologicalClosure ↔ _
          rw [hin e]
        show S.emb i (S.loc w g) ∈ _
        refine (mem (a := (g : 𝔾 p)) rfl).1 ?_
        have hkP : S.proj v (S.loc u.1.place (k u)) ∈ P :=
          (mem (F.prime_place _)).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨some (i, u), rfl⟩))
        rcases hg with h0 | ⟨rfl, rfl⟩
        · exact (hkgen u P hP hkP _).1 (by rw [comp_loc_self h.hom v rfl hgD, h0])
        · obtain ⟨g₁, h1, h2, e⟩ := hc.2 hw hd hv
          refine (hkgen u P hP hkP _).2 (S.loc w g₁) (by rw [comp_loc_self h.hom v rfl h1, h2]) ((mem rfl).2 ?_)
          rw [← e]
          exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨none, rfl⟩)
      · rw [S.loc_of_not_mem_D fun k => hgD k.1, map_one]
        exact one_mem _
    · rw [S.loc_of_not_mem hw, map_one]
      exact one_mem _

end ArtinAllFieldsProofs.TorusHomComponents
