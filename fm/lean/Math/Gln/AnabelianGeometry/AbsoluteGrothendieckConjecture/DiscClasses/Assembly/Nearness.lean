import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement

namespace AbsoluteGrothendieck.DiscClassDeformation.Top
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

theorem near_refl_of_additive {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) {μ : ℝ} (hμ : 0 ≤ μ) (x : CC) :
    Near β μ x x := by
  have h0 : β 0 = 0 := by have := hβ 0 0; rw [add_zero] at this; linear_combination -this
  exact ⟨0, by simpa [h0] using hμ⟩

theorem near_symm_of_additive₂ {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) {μ : ℝ} {x y : CC}
    (hx : Near β μ x y) : Near β μ y x := by
  have h0 : β 0 = 0 := by have := hβ 0 0; rw [add_zero] at this; linear_combination -this
  obtain ⟨a, ha⟩ := hx
  have hn : β (-a) = -β a := by have := hβ a (-a); rw [add_neg_cancel, h0] at this; linear_combination -this
  refine ⟨-a, ?_⟩
  have e : x - y - -β a = -(y - x - β a) := by ring
  rw [hn, e, norm_neg]
  exact ha

theorem near_trans_of_additive₂ [IsUltrametricDist CC] {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b)
    {μ : ℝ} {x y z : CC} (hx : Near β μ x y) (hy : Near β μ y z) : Near β μ x z := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, ?_⟩
  have : z - x - β (a + b) = (y - x - β a) + (z - y - β b) := by rw [hβ]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem near_of_radius_le {β : (Fin h → ℤ_[p]) → CC} {μ μ' : ℝ} (hμ : μ ≤ μ') {x y : CC} (hx : Near β μ x y) :
    Near β μ' x y := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, ha.trans hμ⟩

theorem exists_separated_subset_representatives {α : Type} (N : α → α → Prop) (hr : ∀ x, N x x) (hs : ∀ x y, N x y → N y x) (S : Finset α) :
    ∃ S' : Finset α, S' ⊆ S ∧ (∀ x ∈ S', ∀ x' ∈ S', N x x' → x = x') ∧ ∀ x ∈ S, ∃ x0 ∈ S', N x0 x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨S', h1, h2, h3⟩ := ih
    by_cases hx : ∃ x0 ∈ S', N x0 a
    · refine ⟨S', h1.trans (Finset.subset_insert _ _), h2, fun x hx' => ?_⟩
      rcases Finset.mem_insert.1 hx' with rfl | hx'
      · exact hx
      · exact h3 x hx'
    · refine ⟨insert a S', Finset.insert_subset_insert _ h1, fun x hx1 x' hx2 hn => ?_, fun x hx' => ?_⟩
      · rcases Finset.mem_insert.1 hx1 with e1 | hx1 <;> rcases Finset.mem_insert.1 hx2 with e2 | hx2
        · rw [e1, e2]
        · exact absurd ⟨x', hx2, hs _ _ (e1 ▸ hn)⟩ hx
        · exact absurd ⟨x, hx1, e2 ▸ hn⟩ hx
        · exact h2 x hx1 x' hx2 hn
      · rcases Finset.mem_insert.1 hx' with rfl | hx'
        · exact ⟨x, Finset.mem_insert_self _ _, hr x⟩
        · obtain ⟨x0, h4, h5⟩ := h3 x hx'
          exact ⟨x0, Finset.mem_insert_of_mem h4, h5⟩

variable {m R f : ℕ}

theorem le_W0 (L : LeafModule₂ p CC m h R f) (hd : L.dK ≠ 0) (W : Submodule (LeafSeriesFractionField m CC) (Fin R → LeafSeriesFractionField m CC))
    (h0 : L.W0 ≤ W) (h1 : Module.finrank (LeafSeriesFractionField m CC) W - 1 = 0) : W = L.W0 := by
  have h2 : Module.finrank (LeafSeriesFractionField m CC) L.W0 = 1 := finrank_span_singleton hd
  exact (Submodule.eq_of_le_of_finrank_le h0 (by omega)).symm

theorem good_cond {L : LeafModule₂ p CC m h R f} {μ : ℝ} {r : Fin (m + 1) → ℝ} (hμ : 0 < μ) (hG : L.Good μ r) :
    Cond L μ r := ⟨hμ, hG.2.1, hG.2.2.1⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.Top
