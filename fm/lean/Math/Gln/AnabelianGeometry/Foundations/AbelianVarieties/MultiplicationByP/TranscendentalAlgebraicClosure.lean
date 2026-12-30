import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem eq_sq_mul_of_second_difference (q : ℕ → ℚ) (h0 : q 0 = 0)
    (hq : ∀ n, q (n + 2) + q n = 2 * q (n + 1) + 2 * q 1) : ∀ n, q n = (n : ℚ) ^ 2 * q 1 := by
  have key : ∀ n, q n = (n : ℚ) ^ 2 * q 1 ∧ q (n + 1) = ((n : ℚ) + 1) ^ 2 * q 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have := hq n
      rw [ih.1, ih.2] at this
      push_cast
      linarith
  exact fun n => (key n).1

theorem mem_of_isAlgebraic_of_isAlgClosed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
    [IsAlgClosed M] (a : Ω) (ha : IsAlgebraic M a) : a ∈ M := by
  have hi : IsIntegral M a := ha.isIntegral
  have : Algebra.IsAlgebraic M (IntermediateField.adjoin M {a}) :=
    IntermediateField.isAlgebraic_adjoin_simple hi
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin M {a})
  have ha' : a ∈ (⊥ : IntermediateField M Ω) := hb ▸ IntermediateField.mem_adjoin_simple_self M a
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ha'
  rw [← hc]; exact c.2

theorem trdeg_adjoin_singleton_lt_aleph0 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : Ω) :
    Algebra.trdeg K (IntermediateField.adjoin K {a}) < Cardinal.aleph0 := by
  have : Algebra.EssFiniteType K (IntermediateField.adjoin K {a}) :=
    IntermediateField.essFiniteType_iff.2 ⟨{a}, by simp⟩
  exact trdeg_lt_aleph0 _ _

theorem transcendental_algebraicClosure_of_transcendental₂ {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] (τ : Ω)
    (hτ : Transcendental M τ) : Transcendental (algebraicClosure M Ω) τ :=
  (Algebra.IsAlgebraic.transcendental_iff M (algebraicClosure M Ω)).1 hτ

end PadicSections.G.Mv
