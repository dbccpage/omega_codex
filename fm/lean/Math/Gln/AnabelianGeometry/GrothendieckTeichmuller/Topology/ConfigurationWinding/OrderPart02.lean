import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

namespace LaminarSiblingOrder

open Classical

variable {I : Type}

theorem sibling_symm {L : List (Set I)} {A : Set I} {i j : I} (h : Sib L A i j) : Sib L A j i := by
  rcases h with rfl | ⟨B, hB, hBA, hiB, hjB⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨B, hB, hBA, hjB, hiB⟩

theorem sibling_trans {L : List (Set I)} (hL : Lam L) {A : Set I} {i j k : I}
    (h1 : Sib L A i j) (h2 : Sib L A j k) : Sib L A i k := by
  rcases h1 with rfl | ⟨B, hB, hBA, hiB, hjB⟩
  · exact h2
  rcases h2 with rfl | ⟨C, hC, hCA, hjC, hkC⟩
  · exact Or.inr ⟨B, hB, hBA, hiB, hjB⟩
  rcases hL B hB C hC with hBC | hCB | hd
  · exact Or.inr ⟨C, hC, hCA, hBC hiB, hkC⟩
  · exact Or.inr ⟨B, hB, hBA, hiB, hCB hkC⟩
  · exact (Set.disjoint_left.1 hd hjB hjC).elim

theorem rp [Finite I] (L : List (Set I)) (hL : Lam L) (A : Set I) (hA : A ∈ L ∨ A = Set.univ) :
    ∃ (S : Set I), IsChildRepresentative L A (Function.Embedding.subtype (· ∈ S)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have := Fintype.ofFinite I
  let r : I → ℕ := fun i => (e i : ℕ)
  have hr : Function.Injective r := fun a b h => e.injective (Fin.ext h)
  let S : Set I := {i | i ∈ A ∧ ∀ j ∈ A, Sib L A i j → r i ≤ r j}
  refine ⟨S, hA, fun j => j.2.1, ?_⟩
  intro i hi
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun j => j ∈ A ∧ Sib L A i j)) r
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, Or.inl rfl⟩⟩
  have hm' : m ∈ A ∧ Sib L A i m := (Finset.mem_filter.1 hm).2
  have hmS : m ∈ S := ⟨hm'.1, fun j hj hmj =>
    hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, sibling_trans hL hm'.2 hmj⟩)⟩
  refine ⟨⟨m, hmS⟩, hm'.2, ?_⟩
  rintro ⟨y, hy⟩ hiy
  have hiy' : Sib L A i y := hiy
  have hmy : Sib L A m y := sibling_trans hL (sibling_symm hm'.2) hiy'
  have h1 : r m ≤ r y := hmS.2 y hy.1 hmy
  have h2 : r y ≤ r m := hy.2 m hm'.1 (sibling_symm hmy)
  exact Subtype.ext (hr (le_antisymm h2 h1))

def IsIntervalOn (f : I → ℝ) (s : Finset I) (A : Set I) : Prop :=
  ∀ i ∈ s, i ∈ A → ∀ k ∈ s, k ∈ A → ∀ j ∈ s, f i ≤ f j → f j ≤ f k → j ∈ A

theorem twin (L : List (Set I)) (hL : Lam L) (s : Finset I) (hs : 2 ≤ s.card) (u : I) :
    ∃ w ∈ s, w ≠ u ∧ ∃ t ∈ s, t ≠ w ∧ ∀ A ∈ L, (w ∈ A → t ∉ A → ∀ x ∈ s, x ∈ A → x = w) ∧
      (t ∈ A → w ∉ A → ∀ x ∈ s, x ∈ A → x = t) := by
  let C : Finset (Finset I) :=
    insert s (((L.map (fun A => s.filter (· ∈ A))).toFinset).filter (fun X => 2 ≤ X.card))
  obtain ⟨M, hMC, hMmin⟩ := Finset.exists_min_image C Finset.card ⟨s, Finset.mem_insert_self _ _⟩
  have hM : (M = s ∨ ∃ B ∈ L, M = s.filter (· ∈ B)) ∧ 2 ≤ M.card := by
    rcases Finset.mem_insert.1 hMC with h | h
    · exact ⟨Or.inl h, h ▸ hs⟩
    · rw [Finset.mem_filter, List.mem_toFinset, List.mem_map] at h
      obtain ⟨⟨B, hB, hBM⟩, h2⟩ := h
      exact ⟨Or.inr ⟨B, hB, hBM.symm⟩, h2⟩
  have hMs : M ⊆ s := by
    rcases hM.1 with h | ⟨B, _, h⟩
    · rw [h]
    · rw [h]; exact Finset.filter_subset _ _
  have key : ∀ w ∈ M, ∀ t ∈ M, ∀ A ∈ L, w ∈ A → t ∉ A → ∀ x ∈ s, x ∈ A → x = w := by
    intro w hw t ht A hA hwA htA x hx hxA
    by_contra hxw
    have hX : s.filter (· ∈ A) ∈ C := by
      refine Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨A, hA, rfl⟩), ?_⟩)
      have hsub : ({w, x} : Finset I) ⊆ s.filter (· ∈ A) := by
        intro y hy
        rcases Finset.mem_insert.1 hy with hy | hy
        · rw [hy]; exact Finset.mem_filter.2 ⟨hMs hw, hwA⟩
        · rw [Finset.mem_singleton.1 hy]; exact Finset.mem_filter.2 ⟨hx, hxA⟩
      calc 2 = ({w, x} : Finset I).card := (Finset.card_pair_eq_two_iff.2 (Ne.symm hxw)).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hle := hMmin _ hX
    rcases hM.1 with h | ⟨B, hB, h⟩
    · have heq : s.filter (· ∈ A) = s :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h] at hle; exact hle)
      have : t ∈ s.filter (· ∈ A) := by rw [heq]; exact hMs ht
      exact htA (Finset.mem_filter.1 this).2
    · rcases hL A hA B hB with hAB | hBA | hd
      · have hsub : s.filter (· ∈ A) ⊆ M := by
          rw [h]; intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hAB hy.2⟩
        have heq := Finset.eq_of_subset_of_card_le hsub hle
        have : t ∈ s.filter (· ∈ A) := by rw [heq]; exact ht
        exact htA (Finset.mem_filter.1 this).2
      · have : t ∈ s.filter (· ∈ B) := by rw [← h]; exact ht
        exact htA (hBA (Finset.mem_filter.1 this).2)
      · have : w ∈ s.filter (· ∈ B) := by rw [← h]; exact hw
        exact Set.disjoint_left.1 hd hwA (Finset.mem_filter.1 this).2
  have h2 := hM.2
  obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (by omega : 1 < M.card) u
  obtain ⟨t, ht, htw⟩ := Finset.exists_mem_ne (by omega : 1 < M.card) w
  exact ⟨w, hMs hw, hwu, t, hMs ht, htw, fun A hA => ⟨key w hw t ht A hA, key t ht w hw A hA⟩⟩

theorem gap (T : Finset ℝ) (c : ℝ) : ∃ x < c, ∀ y ∈ T, y < c → y < x := by
  by_cases hT : (T.filter (· < c)).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (T.filter (· < c)) id hT
    have hmc : m < c := (Finset.mem_filter.1 hm).2
    refine ⟨(m + c) / 2, by linarith, fun y hy hyc => ?_⟩
    have : y ≤ m := hmax y (Finset.mem_filter.2 ⟨hy, hyc⟩)
    linarith
  · exact ⟨c - 1, by linarith, fun y hy hyc => absurd ⟨y, Finset.mem_filter.2 ⟨hy, hyc⟩⟩ hT⟩

end LaminarSiblingOrder
end PadicSections.GrothendieckTeichmullerTheory
