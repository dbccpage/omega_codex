import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.OrderPart02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

namespace LaminarSiblingOrder

open Classical

variable {I : Type}

theorem ordFin (L : List (Set I)) (hL : Lam L) :
    ∀ (n : ℕ) (s : Finset I), s.card = n → ∀ u ∈ s, ∃ f : I → ℝ, Set.InjOn f s ∧
      (∀ A ∈ L, IsIntervalOn f s A) ∧ ∀ i ∈ s, f i ≤ f u := by
  intro n
  induction n with
  | zero => intro s hs u hu; rw [Finset.card_eq_zero.1 hs] at hu; simp at hu
  | succ n ih =>
    intro s hs u hu
    rcases Nat.lt_or_ge n 1 with hn | hn
    · have hn0 : n = 0 := by omega
      subst hn0
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
      have hua : u = a := Finset.mem_singleton.1 hu
      subst hua
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · intro x hx y hy _
        rw [Finset.mem_coe, Finset.mem_singleton] at hx hy; rw [hx, hy]
      · intro A _ i hi hiA k _ _ j hj _ _
        rw [Finset.mem_singleton] at hi hj; rw [hj, ← hi]; exact hiA
      · intro i _; exact le_rfl
    · obtain ⟨w, hws, hwu, t, hts, htw, htwin⟩ := twin L hL s (by omega) u
      have hcard : (s.erase w).card = n := by rw [Finset.card_erase_of_mem hws]; omega
      have hu' : u ∈ s.erase w := Finset.mem_erase.2 ⟨hwu.symm, hu⟩
      obtain ⟨f, hinj, hiv, hmax⟩ := ih (s.erase w) hcard u hu'
      obtain ⟨x, hxt, hgap⟩ := gap ((s.erase w).image f) (f t)
      let g : I → ℝ := Function.update f w x
      have hgw : g w = x := Function.update_self _ _ _
      have hg : ∀ j, j ≠ w → g j = f j := fun j hj => Function.update_of_ne hj _ _
      have ht' : t ∈ s.erase w := Finset.mem_erase.2 ⟨htw, hts⟩
      have hcmp : ∀ y ∈ s.erase w, (f y < f t ∧ f y < x) ∨ (f t ≤ f y ∧ x < f y) := by
        intro y hy
        rcases lt_or_ge (f y) (f t) with h | h
        · exact Or.inl ⟨h, hgap _ (Finset.mem_image_of_mem f hy) h⟩
        · exact Or.inr ⟨h, by linarith⟩
      have hne : ∀ y, y ∈ s → y ≠ w → y ∈ s.erase w := fun y hy hyw => Finset.mem_erase.2 ⟨hyw, hy⟩
      refine ⟨g, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe] at ha hb
        by_cases haw : a = w
        · by_cases hbw : b = w
          · rw [haw, hbw]
          · exfalso
            rw [haw, hgw, hg b hbw] at hab
            rcases hcmp b (hne b hb hbw) with h | h <;> linarith [h.1, h.2]
        · by_cases hbw : b = w
          · exfalso
            rw [hbw, hgw, hg a haw] at hab
            rcases hcmp a (hne a ha haw) with h | h <;> linarith [h.1, h.2]
          · rw [hg a haw, hg b hbw] at hab
            exact hinj (hne a ha haw) (hne b hb hbw) hab
      · intro A hA i hi hiA k hk hkA j hj hij hjk
        obtain ⟨tw1, tw2⟩ := htwin A hA
        by_cases hjw : j = w
        · rw [hjw] at hij hjk ⊢
          by_cases hiw : i = w
          · rw [← hiw]; exact hiA
          by_cases hkw : k = w
          · rw [← hkw]; exact hkA
          rw [hgw, hg i hiw] at hij
          rw [hgw, hg k hkw] at hjk
          have hi' := hne i hi hiw
          have hk' := hne k hk hkw
          have hfi : f i < f t := by
            rcases hcmp i hi' with h | h
            · exact h.1
            · linarith [h.2]
          have hfk : f t ≤ f k := by
            rcases hcmp k hk' with h | h
            · linarith [h.2]
            · exact h.1
          have htA : t ∈ A := hiv A hA i hi' hiA k hk' hkA t ht' hfi.le hfk
          by_contra hwA
          have := tw2 htA hwA i hi hiA
          rw [this] at hfi
          exact lt_irrefl _ hfi
        · have hj' := hne j hj hjw
          by_cases hiw : i = w
          · by_cases hkw : k = w
            · exfalso
              rw [hiw, hgw, hg j hjw] at hij
              rw [hkw, hgw, hg j hjw] at hjk
              rcases hcmp j hj' with h | h <;> linarith [h.1, h.2]
            · rw [hiw, hgw, hg j hjw] at hij
              rw [hg j hjw, hg k hkw] at hjk
              have hwA : w ∈ A := hiw ▸ hiA
              have hk' := hne k hk hkw
              have hfj : f t ≤ f j := by
                rcases hcmp j hj' with h | h
                · linarith [h.2]
                · exact h.1
              by_cases htA : t ∈ A
              · exact hiv A hA t ht' htA k hk' hkA j hj' hfj hjk
              · exact absurd (tw1 hwA htA k hk hkA) hkw
          · by_cases hkw : k = w
            · rw [hg i hiw, hg j hjw] at hij
              rw [hkw, hgw, hg j hjw] at hjk
              have hwA : w ∈ A := hkw ▸ hkA
              have hi' := hne i hi hiw
              have hfj : f j < f t := by
                rcases hcmp j hj' with h | h
                · exact h.1
                · linarith [h.2]
              by_cases htA : t ∈ A
              · exact hiv A hA i hi' hiA t ht' htA j hj' hij hfj.le
              · exact absurd (tw1 hwA htA i hi hiA) hiw
            · rw [hg i hiw, hg j hjw] at hij
              rw [hg j hjw, hg k hkw] at hjk
              exact hiv A hA i (hne i hi hiw) hiA k (hne k hk hkw) hkA j hj' hij hjk
      · intro i hi
        rw [hg u hwu.symm]
        by_cases hiw : i = w
        · rw [hiw, hgw]; linarith [hmax t ht']
        · rw [hg i hiw]; exact hmax i (hne i hi hiw)

theorem exists_order_intervals_with_max (I : Type) [Finite I] (L : List (Set I)) (hL : Lam L) (u : I) :
    ∃ o : I ↪ ℝ, (∀ A ∈ L, Itv o A) ∧ ∀ i, o i ≤ o u := by
  have := Fintype.ofFinite I
  obtain ⟨f, hinj, hiv, hmax⟩ := ordFin L hL _ Finset.univ rfl u (Finset.mem_univ u)
  refine ⟨⟨f, fun a b h => hinj (Finset.mem_coe.2 (Finset.mem_univ a))
    (Finset.mem_coe.2 (Finset.mem_univ b)) h⟩, ?_, fun i => hmax i (Finset.mem_univ i)⟩
  intro A hA i hi k hk j hij hjk
  exact hiv A hA i (Finset.mem_univ _) hi k (Finset.mem_univ _) hk j (Finset.mem_univ _) hij hjk

end LaminarSiblingOrder
end PadicSections.GrothendieckTeichmullerTheory
