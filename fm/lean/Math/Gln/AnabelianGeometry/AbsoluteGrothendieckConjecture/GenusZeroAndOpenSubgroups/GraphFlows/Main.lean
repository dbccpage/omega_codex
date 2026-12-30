import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GraphFlows.Lemmas
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GraphFlows
open Finset

section
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (o t : Fin k → Ω) (p : ℕ) [Fact p.Prime]

theorem graph_two {n : ℕ} (ι : Fin n ↪ Fin k) (w : Fin n → ZMod p) (hw : ∀ b, w b ≠ 0)
    (H2 : ∀ z, Flow p o t z → ∑ b, w b * z (ι b) = 0)
    (H3 : ∀ a : Fin n → ZMod p, ∑ b, a b = 0 → ∃ z, Flow p o t z ∧ ∀ b, w b * z (ι b) = a b)
    (P : Finset Ω) (i j : Fin n) (hi : graph_in o t P (ι i)) (hj : graph_in o t Pᶜ (ι j))
    (hS : ∀ z, Flow p o t z → (∀ b, b ≠ i → b ≠ j → z (ι b) = 0) →
      ∀ e, edgeCrosses o t P e → z e = 0) : False := by
  have hij : i ≠ j := by rintro rfl; exact (mem_compl.1 hj.1) hi.1
  obtain ⟨z, hz, hza⟩ := H3 (Pi.single i 1 - Pi.single j 1) (by simp [sum_sub_distrib])
  have hz0 : ∀ b, b ≠ i → b ≠ j → z (ι b) = 0 := by
    intro b hbi hbj
    have h := hza b
    rw [Pi.sub_apply, Pi.single_eq_of_ne hbi, Pi.single_eq_of_ne hbj, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (hw b)
  have hk := graph_key o t p ι w H2 P z hz (hS z hz hz0) i hi
    (fun b hbi hb => hz0 b hbi (fun hbj => by subst hbj; exact (mem_compl.1 hj.1) hb.1))
  have h := hza i
  rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero, hk] at h
  exact one_ne_zero h.symm

theorem graph_cut (s s' : Fin k) (μ : ZMod p) (hss : s ≠ s')
    (hrel : ∀ z, Flow p o t z → z s = μ * z s') :
    ∃ A : Finset Ω, edgeCrosses o t A s ∧ ∀ e, edgeCrosses o t A e → e = s ∨ e = s' := by
  obtain ⟨ξ, hξ⟩ := graph_dual o t p (Pi.single s 1 - μ • Pi.single s' 1)
    (fun z hz => by rw [graph_sum_rel, hrel z hz, sub_self])
  refine ⟨univ.filter (fun ω => ξ ω = ξ (o s)), ?_, ?_⟩
  · have h := hξ s
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hss, smul_zero, sub_zero] at h
    left
    refine ⟨by simp, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    intro h'
    rw [h', sub_self] at h
    exact one_ne_zero h
  · intro e he
    have h := graph_level o t p _ ξ hξ _ e he
    by_contra hne
    push Not at hne
    apply h
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2, smul_zero, sub_zero]

theorem graph_pieces {n : ℕ} (ι : Fin n ↪ Fin k)
    (H1 : ∀ z, Flow p o t z → (∀ b, z (ι b) = 0) → z = 0) (H4 : ∀ ω, 2 ≤ val o t ω)
    (H5 : ∀ s, (∃ z, Flow p o t z ∧ z s ≠ 0) → 3 ≤ val o t (o s) ∧ 3 ≤ val o t (t s))
    (C1 : ∀ s, ∃ z, Flow p o t z ∧ z s ≠ 0)
    (s s' s'' : Fin k) (μ μ' : ZMod p) (h12 : s ≠ s') (h13 : s ≠ s'') (h23 : s' ≠ s'')
    (hrel : ∀ z, Flow p o t z → z s' = μ * z s ∧ z s'' = μ' * z s) :
    ∃ (Pc : Fin 3 → Finset Ω) (bv : Fin 3 → Fin n),
        (∀ x, graph_in o t (Pc x) (ι (bv x))) ∧ (∀ x y, x ≠ y → ∀ ω, ω ∈ Pc x → ω ∉ Pc y) ∧
        ∀ x e, edgeCrosses o t (Pc x) e → e = s ∨ e = s' ∨ e = s'' := by
  obtain ⟨z1, hz1, hz1s⟩ := C1 s'
  obtain ⟨z2, hz2, hz2s⟩ := C1 s''
  obtain ⟨hv1, hv1'⟩ := H5 s' ⟨z1, hz1, hz1s⟩
  obtain ⟨hv2, hv2'⟩ := H5 s'' ⟨z2, hz2, hz2s⟩
  obtain ⟨A1, hs'A1, hcr1⟩ := graph_cut o t p s' s μ h12.symm (fun z hz => (hrel z hz).1)
  obtain ⟨A2, hs''A2, hcr2⟩ := graph_cut o t p s'' s μ' h13.symm (fun z hz => (hrel z hz).2)
  have hsA1 : edgeCrosses o t A1 s := by
    by_contra hn
    apply hz1s
    refine flow_eq_zero_of_unique_crossing_edge o t p A1 s' (fun e he => ?_) hs'A1 z1 hz1
    rcases hcr1 e he with h | h
    · exact h
    · exact absurd (h ▸ he) hn
  have hs''A1 : ¬ edgeCrosses o t A1 s'' := by
    intro h
    rcases hcr1 s'' h with h | h
    · exact h23 h.symm
    · exact h13 h.symm
  obtain ⟨P1, hP1, ho1, ht1⟩ : ∃ P1 : Finset Ω, (∀ e, edgeCrosses o t P1 e ↔ edgeCrosses o t A1 e) ∧
      o s'' ∉ P1 ∧ t s'' ∉ P1 := by
    by_cases ho : o s'' ∈ A1
    · refine ⟨A1ᶜ, edgeCrosses_compl o t A1, by simpa using ho, ?_⟩
      unfold edgeCrosses at hs''A1
      simp only [mem_compl]
      tauto
    · refine ⟨A1, fun e => Iff.rfl, ho, ?_⟩
      unfold edgeCrosses at hs''A1
      tauto
  have hcP1 : ∀ e, edgeCrosses o t P1 e → e = s' ∨ e = s := fun e he => hcr1 e ((hP1 e).1 he)
  have hcP2 : ∀ e, edgeCrosses o t (P1ᶜ ∩ A2) e → e = s ∨ e = s' ∨ e = s'' := by
    intro e he
    rcases edgeCrosses_or_of_inter o t _ _ e he with h | h
    · rcases hcP1 e ((edgeCrosses_compl o t P1 e).1 h) with h | h <;> simp [h]
    · rcases hcr2 e h with h | h <;> simp [h]
  have hcP3 : ∀ e, edgeCrosses o t (P1ᶜ ∩ A2ᶜ) e → e = s ∨ e = s' ∨ e = s'' := by
    intro e he
    rcases edgeCrosses_or_of_inter o t _ _ e he with h | h
    · rcases hcP1 e ((edgeCrosses_compl o t P1 e).1 h) with h | h <;> simp [h]
    · rcases hcr2 e ((edgeCrosses_compl o t A2 e).1 h) with h | h <;> simp [h]
  have hs2 : edgeCrosses o t (P1ᶜ ∩ A2) s'' := by
    unfold edgeCrosses at hs''A2 ⊢
    simp only [mem_inter, mem_compl]
    tauto
  have hs3 : edgeCrosses o t (P1ᶜ ∩ A2ᶜ) s'' := by
    unfold edgeCrosses at hs''A2 ⊢
    simp only [mem_inter, mem_compl]
    tauto
  have hex : ∀ e, edgeCrosses o t P1 e → edgeCrosses o t (P1ᶜ ∩ A2) e → edgeCrosses o t (P1ᶜ ∩ A2ᶜ) e → False := by
    intro e h1 h2 h3
    unfold edgeCrosses at h1 h2 h3
    simp only [mem_inter, mem_compl] at h2 h3
    tauto
  have hsP1 : edgeCrosses o t P1 s := (hP1 s).2 hsA1
  have hs'P1 : edgeCrosses o t P1 s' := (hP1 s').2 hs'A1
  have hx2 : ∃ x, ∀ e, edgeCrosses o t (P1ᶜ ∩ A2) e → e = s'' ∨ e = x := by
    by_cases ha : edgeCrosses o t (P1ᶜ ∩ A2) s
    · by_cases hb : edgeCrosses o t (P1ᶜ ∩ A2) s'
      · exfalso
        apply hz2s
        refine flow_eq_zero_of_unique_crossing_edge o t p (P1ᶜ ∩ A2ᶜ) s'' (fun e he => ?_) hs3 z2 hz2
        rcases hcP3 e he with h | h | h
        · subst h; exact (hex _ hsP1 ha he).elim
        · subst h; exact (hex _ hs'P1 hb he).elim
        · exact h
      · refine ⟨s, fun e he => ?_⟩
        rcases hcP2 e he with h | h | h
        · exact Or.inr h
        · exact absurd (h ▸ he) hb
        · exact Or.inl h
    · refine ⟨s', fun e he => ?_⟩
      rcases hcP2 e he with h | h | h
      · exact absurd (h ▸ he) ha
      · exact Or.inr h
      · exact Or.inl h
  have hx3 : ∃ x, ∀ e, edgeCrosses o t (P1ᶜ ∩ A2ᶜ) e → e = s'' ∨ e = x := by
    by_cases ha : edgeCrosses o t (P1ᶜ ∩ A2ᶜ) s
    · by_cases hb : edgeCrosses o t (P1ᶜ ∩ A2ᶜ) s'
      · exfalso
        apply hz2s
        refine flow_eq_zero_of_unique_crossing_edge o t p (P1ᶜ ∩ A2) s'' (fun e he => ?_) hs2 z2 hz2
        rcases hcP2 e he with h | h | h
        · subst h; exact (hex _ hsP1 he ha).elim
        · subst h; exact (hex _ hs'P1 he hb).elim
        · exact h
      · refine ⟨s, fun e he => ?_⟩
        rcases hcP3 e he with h | h | h
        · exact Or.inr h
        · exact absurd (h ▸ he) hb
        · exact Or.inl h
    · refine ⟨s', fun e he => ?_⟩
      rcases hcP3 e he with h | h | h
      · exact absurd (h ▸ he) ha
      · exact Or.inr h
      · exact Or.inl h
  obtain ⟨x2, hx2⟩ := hx2
  obtain ⟨x3, hx3⟩ := hx3
  obtain ⟨b1, hb1⟩ := exists_cusp_edge_inside_of_three_le_valence o t p ι H1 H4 P1 s' s' s hs'P1 hv1 hv1' hcP1
  obtain ⟨b2, hb2⟩ := exists_cusp_edge_inside_of_three_le_valence o t p ι H1 H4 (P1ᶜ ∩ A2) s'' s'' x2 hs2 hv2 hv2' hx2
  obtain ⟨b3, hb3⟩ := exists_cusp_edge_inside_of_three_le_valence o t p ι H1 H4 (P1ᶜ ∩ A2ᶜ) s'' s'' x3 hs3 hv2 hv2' hx3
  refine ⟨![P1, P1ᶜ ∩ A2, P1ᶜ ∩ A2ᶜ], ![b1, b2, b3], ?_, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact hb1
    · exact hb2
    · exact hb3
  · intro x y hxy ω
    fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> tauto
  · intro x
    fin_cases x
    · intro e he
      rcases hcP1 e he with h | h <;> simp [h]
    · exact hcP2
    · exact hcP3

theorem graph_flow_lin (u v : Fin k → ZMod p) (hu : Flow p o t u) (hv : Flow p o t v) (a b : ZMod p) :
    Flow p o t (a • u - b • v) := by
  have hk : ∀ z, Flow p o t z ↔ graphBoundaryLinearMap o t p z = 0 := fun z =>
    (graph_flow_iff o t p z).trans ⟨fun h => funext h, fun h ω => congrFun h ω⟩
  rw [hk] at *
  rw [map_sub, map_smul, map_smul, hu, hv, smul_zero, smul_zero, sub_zero]

end

theorem graph_main (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FlowsByCuspEdges p := by
  intro Ω _ _ k n o t ι w hw H1 H2 H3 H4 H5
  have C1 : ∀ s, ∃ z, Flow p o t z ∧ z s ≠ 0 := by
    intro s
    by_contra hcon
    push Not at hcon
    obtain ⟨ξ, hξ⟩ := graph_dual o t p (Pi.single s 1 - (0 : ZMod p) • Pi.single s 1)
      (fun z hz => by rw [graph_sum_rel, hcon z hz]; simp)
    have hcrA : ∀ e, edgeCrosses o t (univ.filter (fun ω => ξ ω = ξ (o s))) e → e = s := by
      intro e he
      have h := graph_level o t p _ ξ hξ _ e he
      by_contra hne
      apply h
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, sub_zero]
    have hos : o s ∈ univ.filter (fun ω => ξ ω = ξ (o s)) := by simp
    have hts : t s ∈ (univ.filter (fun ω => ξ ω = ξ (o s)))ᶜ := by
      have h := hξ s
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, zero_smul, sub_zero] at h
      simp only [mem_compl, mem_filter, mem_univ, true_and]
      intro h'
      rw [h', sub_self] at h
      exact one_ne_zero h
    obtain ⟨i, hi⟩ := graph_cusp_in o t p ι H1 H4 _ (o s) hos (by
      have h1 := card_filter_le_one_of_forall_eq _ s hcrA
      have h2 := H4 (o s)
      omega)
    obtain ⟨j, hj⟩ := graph_cusp_in o t p ι H1 H4 _ (t s) hts (by
      have h1 := card_filter_le_one_of_forall_eq _ s (fun e he => hcrA e ((edgeCrosses_compl o t _ e).1 he))
      have h2 := H4 (t s)
      omega)
    exact graph_two o t p ι w hw H2 H3 _ i j hi hj
      (fun z hz _ e he => by rw [hcrA e he]; exact hcon z hz)
  refine ⟨C1, ?_, ?_⟩
  · intro s b μ hs hrel
    obtain ⟨z0, hz0, hz0s⟩ := C1 s
    obtain ⟨hv1, hv2⟩ := H5 s ⟨z0, hz0, hz0s⟩
    have hsb : s ≠ ι b := fun h => hs ⟨b, h.symm⟩
    obtain ⟨A, hsA, hcrA⟩ := graph_cut o t p s (ι b) μ hsb hrel
    by_cases hb : edgeCrosses o t A (ι b)
    · obtain ⟨i, hi⟩ := exists_cusp_edge_inside_of_three_le_valence o t p ι H1 H4 A s s (ι b) hsA hv1 hv2 hcrA
      obtain ⟨j, hj⟩ := exists_cusp_edge_inside_of_three_le_valence o t p ι H1 H4 Aᶜ s s (ι b) ((edgeCrosses_compl o t A s).2 hsA) hv1 hv2
        (fun e he => hcrA e ((edgeCrosses_compl o t A e).1 he))
      have hbi : b ≠ i := by rintro rfl; exact not_edgeCrosses_of_inside o t A _ hi hb
      have hbj : b ≠ j := by
        rintro rfl; exact not_edgeCrosses_of_inside o t Aᶜ _ hj ((edgeCrosses_compl o t A _).2 hb)
      refine graph_two o t p ι w hw H2 H3 A i j hi hj (fun z hz hzo e he => ?_)
      have hzb : z (ι b) = 0 := hzo b hbi hbj
      rcases hcrA e he with rfl | rfl
      · rw [hrel z hz, hzb, mul_zero]
      · exact hzb
    · apply hz0s
      refine flow_eq_zero_of_unique_crossing_edge o t p A s (fun e he => ?_) hsA z0 hz0
      rcases hcrA e he with h | h
      · exact h
      · exact absurd (h ▸ he) hb
  · intro s s' s'' μ μ' h12 h13 h23 _ _ _ hrel
    obtain ⟨Pc, bv, hin, hdis, hcrP⟩ :=
      graph_pieces o t p ι H1 H4 H5 C1 s s' s'' μ μ' h12 h13 h23 hrel
    refine ⟨bv, ?_, ?_⟩
    · intro x y hxy
      by_contra hne
      have h := hdis x y hne _ (hin x).1
      rw [hxy] at h
      exact h (hin y).1
    · intro j j' hjj z hz h1 jumpPattern_of_ne hzs
      have hzs' : z s' = 0 := by rw [(hrel z hz).1, hzs, mul_zero]
      have hzs'' : z s'' = 0 := by rw [(hrel z hz).2, hzs, mul_zero]
      have hk := graph_key o t p ι w H2 (Pc j) z hz
        (fun e he => by rcases hcrP j e he with h | h | h <;> rw [h] <;> assumption)
        (bv j) (hin j) (fun a ha hina => by
          by_cases haj : a = bv j'
          · subst haj
            exact absurd (hin j').1 (hdis j j' hjj _ hina.1)
          · exact jumpPattern_of_ne a ha haj)
      rw [hk] at h1
      exact zero_ne_one h1

theorem graph_no_three (p : ℕ) [Fact p.Prime] (Ω : Type) [Fintype Ω] [DecidableEq Ω] (k n : ℕ)
    (o t : Fin k → Ω) (ι : Fin n ↪ Fin k) (w : Fin n → ZMod p) (hw : ∀ b, w b ≠ 0)
    (H1 : ∀ z, Flow p o t z → (∀ b, z (ι b) = 0) → z = 0)
    (H2 : ∀ z, Flow p o t z → ∑ b, w b * z (ι b) = 0)
    (H3 : ∀ a : Fin n → ZMod p, ∑ b, a b = 0 → ∃ z, Flow p o t z ∧ ∀ b, w b * z (ι b) = a b)
    (H4 : ∀ ω, 2 ≤ val o t ω)
    (H5 : ∀ s, (∃ z, Flow p o t z ∧ z s ≠ 0) → 3 ≤ val o t (o s) ∧ 3 ≤ val o t (t s))
    (s s' s'' : Fin k) (μ μ' : ZMod p) (h12 : s ≠ s') (h13 : s ≠ s'') (h23 : s' ≠ s'')
    (hrel : ∀ z, Flow p o t z → z s' = μ * z s ∧ z s'' = μ' * z s) : False := by
  have C1 := (graph_main p Ω k n o t ι w hw H1 H2 H3 H4 H5).1
  obtain ⟨Pc, bv, hin, hdis, hcrP⟩ :=
    graph_pieces o t p ι H1 H4 H5 C1 s s' s'' μ μ' h12 h13 h23 hrel
  have hne : ∀ x y, x ≠ y → bv x ≠ bv y := by
    intro x y hxy he
    have h := hdis x y hxy _ (hin x).1
    rw [he] at h
    exact h (hin y).1
  have hK : ∀ j z, Flow p o t z → z s = 0 →
      (∀ a, a ≠ bv j → graph_in o t (Pc j) (ι a) → z (ι a) = 0) → w (bv j) * z (ι (bv j)) = 0 := by
    intro j z hz hzs jumpPattern_of_ne
    have hzs' : z s' = 0 := by rw [(hrel z hz).1, hzs, mul_zero]
    have hzs'' : z s'' = 0 := by rw [(hrel z hz).2, hzs, mul_zero]
    exact graph_key o t p ι w H2 (Pc j) z hz
      (fun e he => by rcases hcrP j e he with h | h | h <;> rw [h] <;> assumption) (bv j) (hin j) jumpPattern_of_ne
  have hnin : ∀ x y, x ≠ y → ¬ graph_in o t (Pc x) (ι (bv y)) := fun x y hxy h =>
    hdis x y hxy _ h.1 (hin y).1
  obtain ⟨u, hu, hua⟩ := H3 (Pi.single (bv 0) 1 - Pi.single (bv 1) 1) (by simp [sum_sub_distrib])
  obtain ⟨v, hv, hva⟩ := H3 (Pi.single (bv 0) 1 - Pi.single (bv 2) 1) (by simp [sum_sub_distrib])
  have hu0 : ∀ a, a ≠ bv 0 → a ≠ bv 1 → u (ι a) = 0 := by
    intro a h0 h1
    have h := hua a
    rw [Pi.sub_apply, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (hw a)
  have hv0 : ∀ a, a ≠ bv 0 → a ≠ bv 2 → v (ι a) = 0 := by
    intro a h0 h2
    have h := hva a
    rw [Pi.sub_apply, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h2, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (hw a)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12' : (1 : Fin 3) ≠ 2 := by decide
  have hvs : v s = 0 := by
    have hz := graph_flow_lin o t p u v hu hv (v s) (u s)
    have h := hK 1 _ hz (by simp [mul_comm]) (by
      intro a ha hina
      have ha0 : a ≠ bv 0 := by rintro rfl; exact hnin 1 0 h01.symm hina
      have ha2 : a ≠ bv 2 := by rintro rfl; exact hnin 1 2 h12' hina
      simp [hu0 a ha0 ha, hv0 a ha0 ha2])
    have hv1 : v (ι (bv 1)) = 0 := hv0 _ (hne 1 0 h01.symm) (hne 1 2 h12')
    have hu1 := hua (bv 1)
    rw [Pi.sub_apply, Pi.single_eq_of_ne (hne 1 0 h01.symm), Pi.single_eq_same, zero_sub] at hu1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv1, mul_zero, sub_zero] at h
    rw [mul_left_comm, hu1] at h
    simpa using h
  have h := hK 0 v hv hvs (by
    intro a ha hina
    have ha2 : a ≠ bv 2 := by rintro rfl; exact hnin 0 2 h02 hina
    exact hv0 a ha ha2)
  have hv00 := hva (bv 0)
  rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hne 0 2 h02), sub_zero, h] at hv00
  exact zero_ne_one hv00

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GraphFlows
