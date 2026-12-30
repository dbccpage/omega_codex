import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries

namespace PadicSections.GrothendieckTeichmullerTheory

theorem WindingInjectivity.pts {I : Type} [Finite I] {o : I ↪ ℝ} {L : List (Set I)} (hl : Lam L)
    (hi : ∀ A ∈ L, Itv o A) {A : Set I} (hA : A ∈ L) (hn : A.Nontrivial) (hu : A ≠ Set.univ) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ l, l ∉ A ∧ i ≠ j ∧
      ∀ B ∈ L, B ≠ A → (i ∈ B ∧ j ∈ B ↔ i ∈ B ∧ l ∈ B) := by
  obtain ⟨i, hiA, hmin⟩ := Set.exists_min_image A o (Set.toFinite A) hn.nonempty
  obtain ⟨j, hjA, hmax⟩ := Set.exists_max_image A o (Set.toFinite A) hn.nonempty
  obtain ⟨C, ⟨hC, hAC⟩, hm⟩ := (Set.toFinite {C : Set I | (C ∈ L ∨ C = Set.univ) ∧ A ⊂ C}).exists_minimal
    ⟨Set.univ, Or.inr rfl, Set.ssubset_univ_iff.2 hu⟩
  obtain ⟨l, hlC, hlA⟩ := Set.exists_of_ssubset hAC
  refine ⟨i, hiA, j, hjA, l, hlA, ?_, fun B hB hne => ⟨?_, ?_⟩⟩
  · rintro rfl
    obtain ⟨x, hx, hxi⟩ := hn.exists_ne i
    exact hxi (o.injective (le_antisymm (hmax x hx) (hmin x hx)))
  · rintro ⟨hiB, hjB⟩
    have hAB : A ⊆ B := fun x hx => hi B hB i hiB j hjB x (hmin x hx) (hmax x hx)
    have hB' : B ⊆ C → C ⊆ B := fun h => hm ⟨Or.inl hB, hAB.ssubset_of_ne hne.symm⟩ h
    refine ⟨hiB, ?_⟩
    rcases hC with hC | rfl
    · rcases hl B hB C hC with h | h | h
      · exact hB' h hlC
      · exact h hlC
      · exact (Set.disjoint_left.1 h hiB (hAC.subset hiA)).elim
    · exact hB' (Set.subset_univ _) hlC
  · rintro ⟨hiB, hlB⟩
    rcases hl A hA B hB with h | h | h
    · exact ⟨hiB, h hjA⟩
    · exact (hlA (h hlB)).elim
    · exact (Set.disjoint_left.1 h hiA hiB).elim

theorem WindingInjectivity.pw {α Q : Type} [Monoid Q] (f : α → Q) (A : α) (L : List α)
    (h : ∀ B ∈ L, B ≠ A → f B = 1) : ∃ k : ℕ, (L.map f).prod = f A ^ k ∧ (A ∈ L → 0 < k) := by
  induction L with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons B L ih =>
    obtain ⟨k, hk, hp⟩ := ih fun C hC => h C (List.mem_cons_of_mem _ hC)
    by_cases hB : B = A
    · subst hB
      exact ⟨k + 1, by rw [List.map_cons, List.prod_cons, hk, pow_succ'], fun _ => k.succ_pos⟩
    · refine ⟨k, by rw [List.map_cons, List.prod_cons, hk, h B List.mem_cons_self hB, one_mul],
        fun hA => ?_⟩
      rcases List.mem_cons.1 hA with e | e
      · exact (hB e.symm).elim
      · exact hp e

theorem WindingInjectivity.inj (H : PureBraidPremises) {I : Type} [Finite I] {o : I ↪ ℝ} {L : List (Set I)} {a : M I}
    {g : Set I → G (M I)} (ht : Tor o L a g) : ∀ m : Set I → ProfiniteInt₃,
    (L.map fun A => zp (g A) (m A)).prod = 1 →
    ∀ A ∈ L, A.Nontrivial → A ≠ Set.univ → m A = 1 := by
  classical
  intro m hm A hA hn hu
  obtain ⟨hf, hl, hi⟩ := ht
  obtain ⟨i, hiA, j, hjA, l, hlA, hij, hB⟩ := WindingInjectivity.pts hl hi hA hn hu
  have hil : i ≠ l := fun e => hlA (e ▸ hiA)
  obtain ⟨⟨w, hw⟩, hv⟩ := H.wd.2 I i j i l hij hil
  have key : ∀ B ∈ L, w (zp (g B) (m B)) = m B ^ (cnt [B] 1 i j - cnt [B] 1 i l) := by
    intro B hBL
    have hT := (((H.fr I o a).2.2 g hf).1 B (hi B hBL)).2
    rw [((H.h1.zp (G (M I)) ProfiniteInt₃ (g B)).2.2.1 w (m B)).1, (hv w hw).2 B a _ hT, H.h1.zh.2.1,
      (H.h1.zp ProfiniteInt₃ ProfiniteInt₃ (m B)).1]
  obtain ⟨k, hk, hp⟩ := WindingInjectivity.pw (fun B => w (zp (g B) (m B))) A L fun B hBL hne => by
    have : cnt [B] 1 i j = cnt [B] 1 i l := by
      simp only [cnt, List.map_cons, List.map_nil]
      rw [if_congr (hB B hBL hne) rfl rfl]
    rw [key B hBL, this, sub_self, zpow_zero]
  have hA1 : w (zp (g A) (m A)) = m A := by
    rw [key A hA]
    simp [cnt, hiA, hjA, hlA]
  refine H.h1.zh.2.2.2.2.1 (m A) k (hp hA) ?_
  have h1 := congrArg w hm
  rw [map_list_prod, map_one, List.map_map] at h1
  rw [← hA1, ← hk]
  exact h1

end PadicSections.GrothendieckTeichmullerTheory
