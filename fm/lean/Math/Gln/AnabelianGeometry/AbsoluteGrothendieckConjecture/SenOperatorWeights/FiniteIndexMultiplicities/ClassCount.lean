import Mathlib

namespace AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities

open Finset

theorem sh_count {α : Type*} [AddCommGroup α] [DecidableEq α] (N N' : α → α → Prop) (m m' : α → ℕ)
    (XX XX' Q : Finset α) (n e : ℕ)
    (hN'N : ∀ x y, N' x y → N x y) (hN'r : ∀ x, N' x x)
    (hN's : ∀ x y, N' x y → N' y x) (hN't : ∀ x y z, N' x y → N' y z → N' x z)
    (hm : ∀ x y, N x y → m x = m y) (hm' : ∀ x y, N' x y → m' x = m' y)
    (hX : ∀ x ∈ XX, 0 < m x) (hs : ∑ x ∈ XX, m x = n)
    (hX' : ∀ x ∈ XX', 0 < m' x) (hX'c : ∀ x, 0 < m' x → ∃ x0 ∈ XX', N' x0 x)
    (hs' : ∑ x ∈ XX', m' x = e * n) (hQ : Q.card = e)
    (hQN : ∀ x ∈ XX, ∀ q ∈ Q, N x (x + q))
    (hQs : ∀ x ∈ XX, ∀ y ∈ XX, ∀ q ∈ Q, ∀ q' ∈ Q, N' (x + q) (y + q') → x = y ∧ q = q')
    (hle : ∀ x, m x ≤ m' x) : ∀ x, m' x = m x := by
  classical
  set P := (XX ×ˢ Q).image (fun a => a.1 + a.2) with hP
  have hinj : Set.InjOn (fun a : α × α => a.1 + a.2) ↑(XX ×ˢ Q) := by
    intro a ha b hb hab
    simp only [coe_product, Set.mem_prod, mem_coe] at ha hb
    have h := hQs a.1 ha.1 b.1 hb.1 a.2 ha.2 b.2 hb.2 (by simp only at hab; rw [hab]; exact hN'r _)
    exact Prod.ext h.1 h.2
  have hmem : ∀ y ∈ P, ∃ x ∈ XX, ∃ q ∈ Q, y = x + q := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    exact ⟨a.1, (mem_product.1 ha).1, a.2, (mem_product.1 ha).2, rfl⟩
  have hpos : ∀ y ∈ P, 0 < m' y := by
    intro y hy
    obtain ⟨x, hx, q, hq, rfl⟩ := hmem y hy
    exact lt_of_lt_of_le (by rw [← hm _ _ (hQN x hx q hq)]; exact hX x hx) (hle _)
  have hsP : ∑ y ∈ P, m y = e * n := by
    rw [hP, sum_image hinj, sum_product]
    rw [← hs, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_congr rfl fun q hq => (hm _ _ (hQN x hx q hq)).symm, sum_const, hQ, smul_eq_mul]
  let f : α → α := fun y => if h : ∃ z ∈ XX', N' z y then h.choose else y
  have hf : ∀ y ∈ P, f y ∈ XX' ∧ N' (f y) y := by
    intro y hy
    have h := hX'c y (hpos y hy)
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hfinj : Set.InjOn f ↑P := by
    intro y hy y' hy' hyy
    have h1 := hf y hy
    have h2 := hf y' hy'
    have hyy' : N' y y' := hN't _ _ _ (hN's _ _ h1.2) (by rw [hyy]; exact h2.2)
    obtain ⟨x, hx, q, hq, rfl⟩ := hmem y hy
    obtain ⟨x', hx', q', hq', rfl⟩ := hmem y' hy'
    obtain ⟨h3, h4⟩ := hQs x hx x' hx' q hq q' hq' hyy'
    rw [h3, h4]
  have hsub : P.image f ⊆ XX' := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    exact (hf y hy).1
  have hfm : ∑ y ∈ P.image f, m' y = ∑ y ∈ P, m' y := by
    rw [sum_image hfinj]
    exact sum_congr rfl fun y hy => hm' _ _ (hf y hy).2
  have hle2 : ∑ y ∈ P, m' y ≤ e * n := by
    rw [← hfm, ← hs']; exact sum_le_sum_of_subset hsub
  have heqP : ∑ y ∈ P, m y = ∑ y ∈ P, m' y :=
    le_antisymm (sum_le_sum fun y _ => hle y) (by rw [hsP]; exact hle2)
  have hptP : ∀ y ∈ P, m y = m' y := (sum_eq_sum_iff_of_le fun y _ => hle y).1 heqP
  have hcov : XX' ⊆ P.image f := by
    by_contra hc
    obtain ⟨z, hz, hz'⟩ := not_subset.1 hc
    have := sum_lt_sum_of_subset hsub hz hz' (hX' z hz) (fun _ _ _ => Nat.zero_le _)
    rw [hfm, hs'] at this
    rw [← heqP, hsP] at this
    exact lt_irrefl _ this
  intro x
  rcases Nat.eq_zero_or_pos (m' x) with h0 | h0
  · have := hle x; omega
  obtain ⟨z, hz, hzx⟩ := hX'c x h0
  obtain ⟨y, hy, rfl⟩ := mem_image.1 (hcov hz)
  have hyx : N' y x := hN't _ _ _ (hN's _ _ (hf y hy).2) hzx
  rw [← hm' _ _ hyx, ← hptP y hy, hm _ _ (hN'N _ _ hyx)]

end AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
