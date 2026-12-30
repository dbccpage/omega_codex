import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.RelativeDerivedSubdivision

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Set E} {𝒦 : Set (Finset E)} {U : Finset E → Prop} {b : Finset E → E}

theorem Ctx.down (C : Ctx Ω 𝒦 U b) {ρ : Finset E} (hρ : ρ ∈ RelativeDerivedSubdivision 𝒦 U b) {D : Finset E}
    (hD : D ⊆ ρ) (hne : D.Nonempty) : D ∈ RelativeDerivedSubdivision 𝒦 U b := by
  obtain ⟨-, σ, l, h, rfl⟩ := hρ
  refine ⟨hne, D ∩ σ, l.filter (fun d => b d ∈ D), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases h.base with rfl | ⟨hσ, hn⟩
    · left
      simp
    · by_cases he : D ∩ σ = ∅
      · exact Or.inl he
      · have hm := C.fan.down σ hσ _ Finset.inter_subset_right (Finset.nonempty_iff_ne_empty.2 he)
        exact Or.inr ⟨hm, fun hu => hn (C.up _ hm hu σ hσ Finset.inter_subset_right)⟩
  · exact h.chain.sublist List.filter_sublist
  · exact fun d hd => h.mem d (List.mem_of_mem_filter hd)
  · exact fun d hd => Finset.inter_subset_right.trans (h.sub d (List.mem_of_mem_filter hd))
  · ext v
    constructor
    · intro hv
      have hv' := hD hv
      unfold S at hv' ⊢
      rcases Finset.mem_union.1 hv' with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hv, h1⟩)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
        refine Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨d, ?_, rfl⟩))
        exact List.mem_filter.2 ⟨hd, by simpa using hv⟩
    · intro hv
      unfold S at hv
      rcases Finset.mem_union.1 hv with h1 | h1
      · exact (Finset.mem_inter.1 h1).1
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
        simpa using (List.mem_filter.1 hd).2

theorem Ctx.exists_rep (C : Ctx Ω 𝒦 U b) : ∀ (n : ℕ) (τ : Finset E), τ ∈ 𝒦 → τ.card ≤ n →
    ∀ x, Pos τ x → ∃ σ l, Rep 𝒦 U σ l ∧ top σ l = τ ∧ Pos (S b σ l) x := by
  intro n
  induction n with
  | zero =>
    intro τ hτ hn
    have := (C.fan.ne τ hτ).card_pos
    omega
  | succ n ih =>
    intro τ hτ hn x hx
    by_cases hU : U τ
    · obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨β, hβ, hβb⟩ := C.mark τ hτ hU
      obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image τ (fun v => a v / β v) (C.fan.ne τ hτ)
      set t := a v₀ / β v₀ with ht_def
      have ht : 0 < t := div_pos (ha v₀ hv₀) (hβ v₀ hv₀)
      have hnn : ∀ v ∈ τ, 0 ≤ a v - t * β v := fun v hv =>
        sub_nonneg.2 ((le_div_iff₀ (hβ v hv)).1 (hmin v hv))
      set r := x - t • b τ with hr
      have e1 : ∑ v ∈ τ, (a v - t * β v) • v = r := by
        simp [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hax, hβb, hr]
      have hcl : MemClosedCone (τ.erase v₀) r := by
        refine ⟨fun v => a v - t * β v, fun v hv => hnn v (Finset.mem_of_mem_erase hv), ?_⟩
        rw [← e1, ← Finset.sum_erase_add _ _ hv₀]
        have : a v₀ - t * β v₀ = 0 := by rw [ht_def, div_mul_cancel₀ _ (hβ v₀ hv₀).ne', sub_self]
        rw [this, zero_smul, add_zero]
      have hxr : x = t • b τ + r := by rw [hr]; abel
      by_cases hr0 : r = 0
      · refine ⟨∅, [τ], ⟨Or.inl rfl, List.pairwise_singleton _ _, by simpa using ⟨hτ, hU⟩,
          by simp⟩, rfl, ?_⟩
        rw [S_cons, S_nil, hxr, hr0]
        exact pos_insert_mk (by simp) ht pos_empty_zero
      · obtain ⟨D, hD, hDsub, hDpos⟩ := C.fan.support hτ (Finset.erase_subset v₀ τ) hcl hr0
        have hcard : D.card ≤ n := by
          have := Finset.card_le_card hDsub
          rw [Finset.card_erase_of_mem hv₀] at this
          omega
        obtain ⟨σ, l, h, htop, hpos⟩ := ih D hD hcard r hDpos
        have hsub := h.sub_top
        rw [htop] at hsub
        have hDτ : D ⊂ τ := hDsub.trans_ssubset (Finset.erase_ssubset hv₀)
        have h' : Rep 𝒦 U σ (τ :: l) := by
          refine ⟨h.base, List.pairwise_cons.2 ⟨fun d hd => (hsub.2 d hd).trans_ssubset hDτ, h.chain⟩,
            fun d hd => ?_, fun d hd => ?_⟩
          · rcases List.mem_cons.1 hd with rfl | hd
            · exact ⟨hτ, hU⟩
            · exact h.mem d hd
          · rcases List.mem_cons.1 hd with rfl | hd
            · exact hsub.1.trans hDτ.subset
            · exact h.sub d hd
        refine ⟨σ, τ :: l, h', rfl, ?_⟩
        rw [S_cons, hxr]
        exact pos_insert_mk (C.notin h') ht hpos
    · exact ⟨τ, [], ⟨Or.inr ⟨hτ, hU⟩, List.Pairwise.nil, by simp, by simp⟩, rfl, by rwa [S_nil]⟩

theorem Ctx.zero_case (C : Ctx Ω 𝒦 U b) {σ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ l)
    {x : E} (hx : Pos (S b σ l) x) (h0 : x = 0) : σ = ∅ ∧ l = [] := by
  refine S_eq_empty (b := b) ?_
  by_contra hne
  exact C.fan.pos_ne C.cone (h.top_mem (Finset.nonempty_iff_ne_empty.2 hne)) (C.pos_top h hx) h0

theorem Ctx.top_of (C : Ctx Ω 𝒦 U b) {σ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ l)
    {x : E} (hx : Pos (S b σ l) x) (h0 : x ≠ 0) : top σ l ∈ 𝒦 ∧ Pos (top σ l) x := by
  refine ⟨h.top_mem (b := b) ?_, C.pos_top h hx⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne] at hx
  exact h0 (pos_empty hx)

theorem Ctx.key (C : Ctx Ω 𝒦 U b) {σa σb τ : Finset E} {la lb : List (Finset E)}
    (ha : Rep 𝒦 U σa (τ :: la)) (hb : Rep 𝒦 U σb (τ :: lb)) {p q : E} (hp : Pos (S b σa la) p)
    (hq : Pos (S b σb lb) q) {u : ℝ} (hu : 0 < u) (e : p = u • b τ + q) : False := by
  have hP : Pos τ p := C.pos_top hb (x := p) (by rw [S_cons, e]; exact pos_insert_mk (C.notin hb) hu hq)
  have hp0 : p ≠ 0 := C.fan.pos_ne C.cone ha.head.1 hP
  obtain ⟨hm, hpt⟩ := C.top_of ha.tail hp hp0
  exact (C.top_ssubset_of_rep_cons ha).ne (C.fan.uniq C.cone hm ha.head.1 hpt hP)

theorem Ctx.uniq (C : Ctx Ω 𝒦 U b) {σ σ' : Finset E} (l : List (Finset E)) :
    ∀ (l' : List (Finset E)) (x : E), Rep 𝒦 U σ l → Rep 𝒦 U σ' l' → Pos (S b σ l) x →
      Pos (S b σ' l') x → σ = σ' ∧ l = l' := by
  induction l with
  | nil =>
    intro l' x h h' hx hx'
    by_cases h0 : x = 0
    · obtain ⟨e1, -⟩ := C.zero_case h hx h0
      obtain ⟨e2, e3⟩ := C.zero_case h' hx' h0
      exact ⟨e1.trans e2.symm, e3.symm⟩
    · obtain ⟨m1, p1⟩ := C.top_of h hx h0
      obtain ⟨m2, p2⟩ := C.top_of h' hx' h0
      have e := C.fan.uniq C.cone m1 m2 p1 p2
      rcases l' with _ | ⟨τ', l'⟩
      · exact ⟨e, rfl⟩
      · exfalso
        change σ = τ' at e
        rcases h.base with e' | ⟨-, hn⟩
        · rw [S_nil, e'] at hx
          exact h0 (pos_empty hx)
        · exact hn (by rw [e]; exact h'.head.2.1)
  | cons τ l ih =>
    intro l' x h h' hx hx'
    by_cases h0 : x = 0
    · exact absurd (C.zero_case h hx h0).2 (List.cons_ne_nil _ _)
    obtain ⟨m1, p1⟩ := C.top_of h hx h0
    obtain ⟨m2, p2⟩ := C.top_of h' hx' h0
    have e := C.fan.uniq C.cone m1 m2 p1 p2
    rcases l' with _ | ⟨τ', l'⟩
    · exfalso
      change τ = σ' at e
      rcases h'.base with e' | ⟨-, hn⟩
      · rw [S_nil, e'] at hx'
        exact h0 (pos_empty hx')
      · exact hn (by rw [← e]; exact h.head.2.1)
    · change τ = τ' at e
      subst e
      rw [S_cons] at hx hx'
      obtain ⟨t, ht, r, hr, rfl⟩ := pos_insert (C.notin h) hx
      obtain ⟨t', ht', r', hr', he⟩ := pos_insert (C.notin h') hx'
      rcases lt_trichotomy t t' with hts | rfl | hts
      · refine (C.key h h' hr hr' (sub_pos.2 hts) ?_).elim
        rw [sub_smul, eq_sub_of_add_eq' he]
        abel
      · have er : r = r' := add_left_cancel he
        subst er
        obtain ⟨e1, e2⟩ := ih l' r h.tail h'.tail hr hr'
        exact ⟨e1, by rw [e2]⟩
      · refine (C.key h' h hr' hr (sub_pos.2 hts) ?_).elim
        rw [sub_smul, eq_sub_of_add_eq' he.symm]
        abel

theorem Ctx.setFan (C : Ctx Ω 𝒦 U b) : SetFan Ω (RelativeDerivedSubdivision 𝒦 U b) := by
  refine ⟨fun ρ hρ => hρ.1, ?_, ?_, fun A hA D hD hne => C.down hA hD hne, ?_, ?_⟩
  · rintro _ ⟨-, σ, l, h, rfl⟩ v hv
    unfold S at hv
    rcases Finset.mem_union.1 hv with hv | hv
    · rcases h.base with rfl | ⟨hσ, -⟩
      · simp at hv
      · exact C.fan.sub σ hσ v hv
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      exact C.fan.pos_mem C.cone (h.mem d hd).1 (C.mark d (h.mem d hd).1 (h.mem d hd).2)
  · rintro _ ⟨-, σ, l, h, rfl⟩
    exact C.li h
  · intro x hx
    obtain ⟨τ, ⟨hτ, hxτ⟩, -⟩ := C.fan.cover x hx
    obtain ⟨σ, l, h, -, hpos⟩ := C.exists_rep _ τ hτ le_rfl x hxτ
    have h0 : x ≠ 0 := fun e => C.cone.2.2.2.1 (e ▸ hx)
    refine ⟨S b σ l, ⟨⟨?_, σ, l, h, rfl⟩, hpos⟩, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hpos
      exact h0 (pos_empty hpos)
    · rintro _ ⟨⟨-, σ', l', h', rfl⟩, hpos'⟩
      obtain ⟨rfl, rfl⟩ := C.uniq l' l x h' h hpos' hpos
      rfl
  · intro x hx
    obtain ⟨N, hN, hfin⟩ := C.fan.locfin x hx
    refine ⟨N, hN, ?_⟩
    set W : Set E := ⋃ A ∈ {A | A ∈ 𝒦 ∧ ∃ y ∈ N, MemClosedCone A y}, ↑(A ∪ A.powerset.image b) with hW
    have hWf : W.Finite := hfin.biUnion fun A _ => Finset.finite_toSet _
    refine ((hWf.finite_subsets).preimage Finset.coe_injective.injOn).subset ?_
    rintro _ ⟨⟨hne, σ, l, h, rfl⟩, y, hy, hcl⟩
    have hT : top σ l ∈ {A | A ∈ 𝒦 ∧ ∃ y ∈ N, MemClosedCone A y} :=
      ⟨h.top_mem hne, y, hy, cl_trans (C.S_cl h) hcl⟩
    obtain ⟨hσ, hl⟩ := h.sub_top
    intro v hv
    refine Set.mem_biUnion hT ?_
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_powerset, Set.mem_union, Set.mem_image,
      Finset.mem_coe]
    have hv' : v ∈ S b σ l := hv
    unfold S at hv'
    rcases Finset.mem_union.1 hv' with hv' | hv'
    · exact Or.inl (hσ hv')
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv')
      exact Or.inr ⟨d, by simpa using hl d hd, rfl⟩

end ArtinGaloisProofs.FanDerivedSubdivision
