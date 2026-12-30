import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_fixedPoint_of_invariant_sum_ne_zero {G Y : Type} [Group G] [MulAction G Y] [Fintype Y] (hG : IsPGroup p G)
    (ψ : Y → ZMod p) (hψ : ∀ (g : G) y, ψ (g • y) = ψ y) (hs : ∑ y, ψ y ≠ 0) :
    ∃ y, ψ y ≠ 0 ∧ ∀ g : G, g • y = y := by
  classical
  by_contra hno
  push Not at hno
  apply hs
  have key : ∀ b : ZMod p, b ≠ 0 → p ∣ (Finset.univ.filter (fun a => ψ a = b)).card := by
    intro b hb
    let S := {a : Y // ψ a = b}
    let _ : MulAction G S :=
      { smul := fun g a => ⟨g • a.1, by rw [hψ]; exact a.2⟩
        one_smul := fun a => Subtype.ext (one_smul _ _)
        mul_smul := fun g h a => Subtype.ext (mul_smul _ _ _) }
    have h1 := hG.card_modEq_card_fixedPoints S
    have h2 : IsEmpty (fixedPoints G S) := ⟨fun z => by
      obtain ⟨g, hg⟩ := hno z.1.1 (by rw [z.1.2]; exact hb)
      exact hg (congrArg Subtype.val (z.2 g))⟩
    rw [Nat.card_of_isEmpty (α := ↑(fixedPoints G S)), Nat.card_eq_fintype_card,
      Fintype.card_subtype] at h1
    exact (Nat.modEq_zero_iff_dvd).1 h1
  rw [show ∑ y, ψ y = ∑ y, id (ψ y) from rfl, Finset.sum_comp id ψ]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b = 0
  · simp [hb]
  · obtain ⟨m, hm⟩ := key b hb
    rw [hm]
    simp

theorem exists_fixed_ne_zero_of_sum_ne_zero {G Y : Type} [Group G] [MulAction G Y] [Fintype Y]
    (hG : ∀ g : G, ∃ n : ℕ, ∀ y : Y, g ^ (p ^ n) • y = y)
    (ψ : Y → ZMod p) (hψ : ∀ (g : G) y, ψ (g • y) = ψ y) (hs : ∑ y, ψ y ≠ 0) :
    ∃ y, ψ y ≠ 0 ∧ ∀ g : G, g • y = y := by
  have hP : IsPGroup p (MulAction.toPermHom G Y).range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨n, hn⟩ := hG g
    refine ⟨n, Subtype.ext ?_⟩
    show (MulAction.toPermHom G Y g) ^ (p ^ n) = 1
    rw [← map_pow]
    ext y
    exact hn y
  obtain ⟨y, hy, hf⟩ := exists_fixedPoint_of_invariant_sum_ne_zero p hP ψ (by rintro ⟨_, g, rfl⟩ y; exact hψ g y) hs
  exact ⟨y, hy, fun g => hf ⟨_, g, rfl⟩⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
