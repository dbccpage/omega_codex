import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
noncomputable section
open Classical

variable {G : Type} [Group G] {X : Type} [MulAction G X] {ι : Type}

def Good (g : ι → G) (E0 : Finset (ι × X)) (b : X) (A : Finset X) (t : X → G) (T : Finset (ι × X)) : Prop :=
  b ∈ A ∧ (∀ x ∈ A, t x • b = x) ∧ t b = 1 ∧
    (∀ e ∈ T, e ∉ E0 ∧ e.2 ∈ A ∧ g e.1 • e.2 ∈ A ∧ t (g e.1 • e.2) = g e.1 * t e.2) ∧ T.card + 1 = A.card

theorem good_base (g : ι → G) (E0 : Finset (ι × X)) (b : X) : Good g E0 b {b} (fun _ => 1) ∅ := by
  refine ⟨Finset.mem_singleton_self b, ?_, rfl, ?_, ?_⟩
  · intro x hx; rw [Finset.mem_singleton.mp hx, one_smul]
  · intro e he; simp at he
  · simp

theorem good_out (g : ι → G) (E0 : Finset (ι × X)) (b : X) (A : Finset X) (t : X → G) (T : Finset (ι × X))
    (h : Good g E0 b A t T) (i : ι) (x : X) (he : (i, x) ∉ E0) (hx : x ∈ A) (hy : g i • x ∉ A) :
    Good g E0 b (insert (g i • x) A) (Function.update t (g i • x) (g i * t x)) (insert (i, x) T) := by
  obtain ⟨hb, ht, h1, hT, hc⟩ := h
  have hne : ∀ z ∈ A, z ≠ g i • x := fun z hz hz' => hy (hz' ▸ hz)
  have hTn : (i, x) ∉ T := fun h' => hy (hT _ h').2.2.1
  refine ⟨Finset.mem_insert_of_mem hb, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with hz' | hz'
    · rw [hz', Function.update_self, mul_smul, ht x hx]
    · rw [Function.update_of_ne (hne z hz'), ht z hz']
  · rw [Function.update_of_ne (hne b hb), h1]
  · intro e he'
    rcases Finset.mem_insert.mp he' with h' | h'
    · rw [h']
      refine ⟨he, Finset.mem_insert_of_mem hx, Finset.mem_insert_self _ _, ?_⟩
      dsimp only
      rw [Function.update_self, Function.update_of_ne (hne x hx)]
    · obtain ⟨h0, ha, hb', hq⟩ := hT e h'
      refine ⟨h0, Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb', ?_⟩
      rw [Function.update_of_ne (hne _ hb'), Function.update_of_ne (hne _ ha), hq]
  · rw [Finset.card_insert_of_notMem hTn, Finset.card_insert_of_notMem hy, hc]

theorem good_in (g : ι → G) (E0 : Finset (ι × X)) (b : X) (A : Finset X) (t : X → G) (T : Finset (ι × X))
    (h : Good g E0 b A t T) (i : ι) (x : X) (he : (i, x) ∉ E0) (hx : x ∉ A) (hy : g i • x ∈ A) :
    Good g E0 b (insert x A) (Function.update t x ((g i)⁻¹ * t (g i • x))) (insert (i, x) T) := by
  obtain ⟨hb, ht, h1, hT, hc⟩ := h
  have hne : ∀ z ∈ A, z ≠ x := fun z hz hz' => hx (hz' ▸ hz)
  have hTn : (i, x) ∉ T := fun h' => hx (hT _ h').2.1
  refine ⟨Finset.mem_insert_of_mem hb, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with hz' | hz'
    · rw [hz', Function.update_self, mul_smul, ht _ hy, inv_smul_smul]
    · rw [Function.update_of_ne (hne z hz'), ht z hz']
  · rw [Function.update_of_ne (hne b hb), h1]
  · intro e he'
    rcases Finset.mem_insert.mp he' with h' | h'
    · rw [h']
      refine ⟨he, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hy, ?_⟩
      dsimp only
      rw [Function.update_self, Function.update_of_ne (hne _ hy), mul_inv_cancel_left]
    · obtain ⟨h0, ha, hb', hq⟩ := hT e h'
      refine ⟨h0, Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb', ?_⟩
      rw [Function.update_of_ne (hne _ hb'), Function.update_of_ne (hne _ ha), hq]
  · rw [Finset.card_insert_of_notMem hTn, Finset.card_insert_of_notMem hx, hc]

theorem good_step [Fintype X] (g : ι → G) (E0 : Finset (ι × X)) (b : X)
    (H : ∀ A : Finset X, b ∈ A → (∀ e : ι × X, e ∉ E0 → (e.2 ∈ A ↔ g e.1 • e.2 ∈ A)) → A = Finset.univ)
    (A : Finset X) (t : X → G) (T : Finset (ι × X)) (h : Good g E0 b A t T) (hA : A ≠ Finset.univ) :
    ∃ (A' : Finset X) (t' : X → G) (T' : Finset (ι × X)), Good g E0 b A' t' T' ∧ A'.card = A.card + 1 := by
  by_contra hn
  push_neg at hn
  apply hA
  refine H A h.1 ?_
  rintro ⟨i, x⟩ he
  dsimp only
  constructor
  · intro hx
    by_contra hy
    exact hn _ _ _ (good_out g E0 b A t T h i x he hx hy) (Finset.card_insert_of_notMem hy)
  · intro hy
    by_contra hx
    exact hn _ _ _ (good_in g E0 b A t T h i x he hx hy) (Finset.card_insert_of_notMem hx)

theorem good_all [Fintype X] (g : ι → G) (E0 : Finset (ι × X)) (b : X)
    (H : ∀ A : Finset X, b ∈ A → (∀ e : ι × X, e ∉ E0 → (e.2 ∈ A ↔ g e.1 • e.2 ∈ A)) → A = Finset.univ) :
    ∃ (t : X → G) (T : Finset (ι × X)), Good g E0 b Finset.univ t T := by
  have key : ∀ k : ℕ, k + 1 ≤ Fintype.card X →
      ∃ (A : Finset X) (t : X → G) (T : Finset (ι × X)), Good g E0 b A t T ∧ A.card = k + 1 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨{b}, _, ∅, good_base g E0 b, Finset.card_singleton b⟩
    | succ k ih =>
      intro hk
      obtain ⟨A, t, T, hg, hc⟩ := ih (by omega)
      have hA : A ≠ Finset.univ := by
        intro hu; rw [hu, Finset.card_univ] at hc; omega
      obtain ⟨A', t', T', hg', hc'⟩ := good_step g E0 b H A t T hg hA
      exact ⟨A', t', T', hg', by omega⟩
  have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨b⟩
  obtain ⟨A, t, T, hg, hc⟩ := key (Fintype.card X - 1) (by omega)
  have hA : A = Finset.univ := Finset.eq_univ_of_card A (by omega)
  exact ⟨t, T, hA ▸ hg⟩

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
