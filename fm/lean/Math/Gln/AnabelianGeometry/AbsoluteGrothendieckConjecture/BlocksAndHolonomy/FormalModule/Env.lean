import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.FormalModule.Basic

namespace AbsoluteGrothendieck.HolonomyTower.Int
open AbsoluteGrothendieck.T0
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f : ℕ}

structure it_Env (L : LeafModule₂ p CC 1 h R f) (r : Fin 2 → ℝ) where
  H : Subring (PS 1 CC)
  hH : (H : Set (PS 1 CC)) = HolomorphicFunctions L.β r
  O : Subring (LeafSeriesFractionField 1 CC)
  hO : (O : Set (LeafSeriesFractionField 1 CC)) = MeromorphicLocalRing L.β r
  T : Subring (LeafSeriesFractionField 1 CC)
  hT : (T : Set (LeafSeriesFractionField 1 CC)) = FormalLocalRing CC
  OT : MeromorphicLocalRing L.β r ⊆ FormalLocalRing CC
  ρ : PS 1 CC →+* PS 1 CC
  hρ : ∀ g, ρ g = res g
  X0 : MvPowerSeries.X 0 ∈ HolomorphicFunctions L.β r
  van : ∀ x : LeafSeriesFractionField 1 CC, (∀ N : ℕ, ∃ y ∈ FormalLocalRing CC, x = sK 1 CC ^ N * y) → x = 0
  int : ∀ x ∈ FormalLocalRing CC, ∀ (N : ℕ) (a : PS 1 CC), sK 1 CC ^ N * x = ik a → ∃ a', x = ik a'

namespace it_Env
variable {L : LeafModule₂ p CC 1 h R f} {r : Fin 2 → ℝ} (E : it_Env L r)
include E

theorem hl {a : PS 1 CC} : a ∈ HolomorphicFunctions L.β r ↔ a ∈ E.H := by rw [← E.hH]; rfl
theorem oc {x : LeafSeriesFractionField 1 CC} : x ∈ MeromorphicLocalRing L.β r ↔ x ∈ E.O := by rw [← E.hO]; rfl
theorem ot {x : LeafSeriesFractionField 1 CC} : x ∈ FormalLocalRing CC ↔ x ∈ E.T := by rw [← E.hT]; rfl

theorem res_one : res (1 : PS 1 CC) ≠ 0 := by rw [← E.hρ 1, map_one]; exact one_ne_zero

theorem res_mul (a b : PS 1 CC) : res (a * b) = res a * res b := by simp only [← E.hρ, map_mul]

theorem formalModule_lemma1 {g : PS 1 CC} (hg : res g ≠ 0) : (ik g : LeafSeriesFractionField 1 CC) ≠ 0 := by
  intro h0
  apply hg
  have : g = 0 := IsFractionRing.injective (PS 1 CC) (LeafSeriesFractionField 1 CC) (by rw [map_zero]; exact h0)
  rw [this, ← E.hρ 0, map_zero]

theorem formalModule_lemma2 {a : PS 1 CC} (ha : a ∈ E.H) : (ik a : LeafSeriesFractionField 1 CC) ∈ E.O :=
  E.oc.1 ⟨a, E.hl.2 ha, 1, E.hl.2 E.H.one_mem, E.res_one, by simp⟩

theorem formalModule_lemma3 {g : PS 1 CC} (hg : g ∈ E.H) (h0 : res g ≠ 0) : (ik g : LeafSeriesFractionField 1 CC)⁻¹ ∈ E.O :=
  E.oc.1 ⟨1, E.hl.2 E.H.one_mem, g, E.hl.2 hg, h0, by rw [inv_mul_cancel₀ (E.formalModule_lemma1 h0), map_one]⟩

theorem formalModule_lemma4 (a : PS 1 CC) : (ik a : LeafSeriesFractionField 1 CC) ∈ E.T := E.ot.1 ⟨a, 1, E.res_one, by simp⟩

theorem formalModule_lemma5 {x : LeafSeriesFractionField 1 CC} (hx : x ∈ E.O) : x ∈ E.T := E.ot.1 (E.OT (E.oc.2 hx))

theorem clear {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ∀ i, ψ i ∈ E.O) :
    ∃ G ∈ E.H, res G ≠ 0 ∧ ∀ i, ∃ a ∈ E.H, (ik G : LeafSeriesFractionField 1 CC) * ψ i = ik a := by
  have key : ∀ s : Finset (Fin R), ∃ G ∈ E.H, res G ≠ 0 ∧
      ∀ i ∈ s, ∃ a ∈ E.H, (ik G : LeafSeriesFractionField 1 CC) * ψ i = ik a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, E.H.one_mem, E.res_one, by simp⟩
    | insert j s _ ih =>
      obtain ⟨G, hG, hG0, hs⟩ := ih
      obtain ⟨a, ha, g, hg, hg0, he⟩ := E.oc.2 (hψ j)
      refine ⟨G * g, E.H.mul_mem hG (E.hl.1 hg), by rw [E.res_mul]; exact mul_ne_zero hG0 hg0, ?_⟩
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨G * a, E.H.mul_mem hG (E.hl.1 ha), by rw [map_mul, map_mul, ← he]; ring⟩
      · obtain ⟨b, hb, hbe⟩ := hs i hi
        exact ⟨g * b, E.H.mul_mem (E.hl.1 hg) hb, by rw [map_mul, map_mul, ← hbe]; ring⟩
  obtain ⟨G, hG, hG0, hs⟩ := key Finset.univ
  exact ⟨G, hG, hG0, fun i => hs i (Finset.mem_univ i)⟩

end it_Env
end
end AbsoluteGrothendieck.HolonomyTower.Int
