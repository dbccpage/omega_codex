import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Schreier.SpanningTree

namespace AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
open AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
noncomputable section
open Classical

variable {G : Type} [Group G] {X : Type} [MulAction G X] {ι : Type}

def sc_Span (g : ι → G) (b : X) (A : Finset X) (T : Finset (ι × X)) : Prop :=
  ∀ S : Set X, b ∈ S → (∀ e ∈ T, e.2 ∈ S ↔ g e.1 • e.2 ∈ S) → ∀ x ∈ A, x ∈ S

theorem sc_step [Fintype X] (g : ι → G) (b : X)
    (H : ∀ A : Finset X, b ∈ A → (∀ e : ι × X, e.2 ∈ A ↔ g e.1 • e.2 ∈ A) → A = Finset.univ)
    (A : Finset X) (t : X → G) (T : Finset (ι × X)) (h : Good g ∅ b A t T) (hs : sc_Span g b A T)
    (hA : A ≠ Finset.univ) :
    ∃ (A' : Finset X) (t' : X → G) (T' : Finset (ι × X)),
      (Good g ∅ b A' t' T' ∧ sc_Span g b A' T') ∧ A'.card = A.card + 1 := by
  by_contra hn
  apply hA
  refine H A h.1 ?_
  rintro ⟨i, x⟩
  dsimp only
  constructor
  · intro hx
    by_contra hy
    refine hn ⟨_, _, _, ⟨good_out g ∅ b A t T h i x (by simp) hx hy, ?_⟩, Finset.card_insert_of_notMem hy⟩
    intro S hb hS z hz
    have hA' := hs S hb fun e he => hS e (Finset.mem_insert_of_mem he)
    rcases Finset.mem_insert.mp hz with hz' | hz'
    · rw [hz']
      exact (hS (i, x) (Finset.mem_insert_self _ _)).1 (hA' x hx)
    · exact hA' z hz'
  · intro hy
    by_contra hx
    refine hn ⟨_, _, _, ⟨good_in g ∅ b A t T h i x (by simp) hx hy, ?_⟩, Finset.card_insert_of_notMem hx⟩
    intro S hb hS z hz
    have hA' := hs S hb fun e he => hS e (Finset.mem_insert_of_mem he)
    rcases Finset.mem_insert.mp hz with hz' | hz'
    · rw [hz']
      exact (hS (i, x) (Finset.mem_insert_self _ _)).2 (hA' _ hy)
    · exact hA' z hz'

theorem sc_tree [Fintype X] (g : ι → G) (b : X)
    (H : ∀ A : Finset X, b ∈ A → (∀ e : ι × X, e.2 ∈ A ↔ g e.1 • e.2 ∈ A) → A = Finset.univ) :
    ∃ (t : X → G) (T : Finset (ι × X)), Good g ∅ b Finset.univ t T ∧ sc_Span g b Finset.univ T := by
  have key : ∀ k : ℕ, k + 1 ≤ Fintype.card X → ∃ (A : Finset X) (t : X → G) (T : Finset (ι × X)),
      (Good g ∅ b A t T ∧ sc_Span g b A T) ∧ A.card = k + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{b}, _, ∅, ⟨good_base g ∅ b, ?_⟩, Finset.card_singleton b⟩
      intro S hb _ x hx
      rw [Finset.mem_singleton.mp hx]
      exact hb
    | succ k ih =>
      intro hk
      obtain ⟨A, t, T, hg, hc⟩ := ih (by omega)
      have hA : A ≠ Finset.univ := by
        intro hu; rw [hu, Finset.card_univ] at hc; omega
      obtain ⟨A', t', T', hg', hc'⟩ := sc_step g b H A t T hg.1 hg.2 hA
      exact ⟨A', t', T', hg', by omega⟩
  have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨b⟩
  obtain ⟨A, t, T, hg, hc⟩ := key (Fintype.card X - 1) (by omega)
  have hA : A = Finset.univ := Finset.eq_univ_of_card A (by omega)
  exact ⟨t, T, hA ▸ hg⟩

end
end AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
