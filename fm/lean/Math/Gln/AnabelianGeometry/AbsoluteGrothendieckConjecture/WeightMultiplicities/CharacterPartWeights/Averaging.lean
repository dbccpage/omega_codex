import Mathlib

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1

theorem sum_ite_three_indices_zmod {n N : ℕ} {A : Type} [AddCommMonoid A] (φ : Fin n → ZMod N → A)
    (h0 : ∀ c, φ c 0 = 0) (c c' c'' : Fin n) (h1 : c ≠ c') (h2 : c ≠ c'') (h3 : c' ≠ c'')
    (t u w : ZMod N) :
    ∑ d, φ d (if d = c then t else if d = c' then u else if d = c'' then w else 0) =
      φ c t + φ c' u + φ c'' w := by
  have key : ∀ d, φ d (if d = c then t else if d = c' then u else if d = c'' then w else 0) =
      (if d = c then φ c t else 0) + (if d = c' then φ c' u else 0) +
        (if d = c'' then φ c'' w else 0) := by
    intro d
    by_cases e1 : d = c
    · subst e1; simp [h1, h2]
    · by_cases e2 : d = c'
      · subst e2; simp [e1, h3]
      · by_cases e3 : d = c''
        · subst e3; simp [e1, e2]
        · simp [e1, e2, e3, h0]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem natCast_mul_mem_int_range_of_sum_mem {K : Type} [Field K] {n N : ℕ} [NeZero N] (hn : 3 ≤ n)
    (φ : Fin n → ZMod N → K) (h0 : ∀ c, φ c 0 = 0)
    (hint : ∀ τ : Fin n → ZMod N, ∑ c, τ c = 0 → ∑ c, φ c (τ c) ∈ (Int.castRingHom K).range)
    (c : Fin n) (t : ZMod N) : (N : K) * φ c t ∈ (Int.castRingHom K).range := by
  classical
  obtain ⟨c', h1⟩ : ∃ d, d ∉ ({c} : Finset (Fin n)) := by
    by_contra hh
    push Not at hh
    have h := Finset.card_le_card (fun d _ => hh d : (Finset.univ : Finset (Fin n)) ⊆ {c})
    simp at h
    omega
  obtain ⟨c'', h2⟩ : ∃ d, d ∉ ({c, c'} : Finset (Fin n)) := by
    by_contra hh
    push Not at hh
    have h := Finset.card_le_card (fun d _ => hh d : (Finset.univ : Finset (Fin n)) ⊆ {c, c'})
    have h2 := Finset.card_le_two (a := c) (b := c')
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  simp only [Finset.mem_singleton] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  have n1 : c ≠ c' := fun h => h1 h.symm
  have n2 : c ≠ c'' := fun h => h2.1 h.symm
  have n3 : c' ≠ c'' := fun h => h2.2 h.symm
  have hT : ∀ a u w : ZMod N, a + u + w = 0 →
      φ c a + φ c' u + φ c'' w ∈ (Int.castRingHom K).range := by
    intro a u w h
    rw [← sum_ite_three_indices_zmod φ h0 c c' c'' n1 n2 n3]
    apply hint
    rw [sum_ite_three_indices_zmod (fun _ s => s) (fun _ => rfl) c c' c'' n1 n2 n3]
    exact h
  have hC : ∀ j : ZMod N, φ c t + φ c' (j * t) - φ c' ((j + 1) * t) ∈
      (Int.castRingHom K).range := by
    intro j
    have hA := hT t (j * t) (-((j + 1) * t)) (by ring)
    have hB := hT 0 ((j + 1) * t) (-((j + 1) * t)) (by ring)
    have h := Subring.sub_mem _ hA hB
    rw [h0] at h
    convert h using 1
    ring
  have hS := Subring.sum_mem _ (fun j (_ : j ∈ (Finset.univ : Finset (ZMod N))) => hC j)
  have e : ∑ j : ZMod N, (φ c t + φ c' (j * t) - φ c' ((j + 1) * t)) = (N : K) * φ c t := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j => φ c' (j * t))
    simp only [Equiv.coe_addRight] at h
    rw [h]
    ring
  rwa [e] at hS

end AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1
