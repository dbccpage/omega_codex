import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.OddAdditiveFunction.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Odd

theorem phi_zero' {M : ℕ} [NeZero M] (h : (ZMod M)ˣ) : phi h 0 = 0 := by
  simp [phi]

theorem bracket_inj {M : ℕ} [NeZero M] {s t : ZMod M} (hst : bracket s = bracket t) : s = t := by
  have hM : (0 : ℚ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have key : ∀ u : ZMod M, u ≠ 0 → bracket u < 1 := by
    intro u hu
    simp only [bracket, hu, if_false]
    rw [div_lt_one hM]
    exact_mod_cast ZMod.val_lt u
  by_cases hs : s = 0
  · by_cases ht : t = 0
    · rw [hs, ht]
    · exfalso
      have h1 : bracket s = 1 := by simp [bracket, hs]
      have := key t ht
      linarith
  · by_cases ht : t = 0
    · exfalso
      have h1 : bracket t = 1 := by simp [bracket, ht]
      have := key s hs
      linarith
    · simp only [bracket, hs, ht, if_false] at hst
      have hM' : (M : ℚ) ≠ 0 := ne_of_gt hM
      have : (s.val : ℚ) = t.val := by
        field_simp at hst
        exact hst
      exact ZMod.val_injective M (by exact_mod_cast this)

theorem odd_additive_step_thm {M : ℕ} [NeZero M] (h : (ZMod M)ˣ)
    (hyp : ∀ a b : ZMod M, phi h a + phi h b + phi h (-a - b) = 0) :
    phi h 0 = 0 ∧ (∀ s, phi h (-s) = -phi h s) ∧
      (∀ a b, phi h (a + b) = phi h a + phi h b) ∧ (∀ s, phi h s = 0) ∧
      (h : ZMod M) = 1 := by
  have h0 := phi_zero' h
  have hodd : ∀ s, phi h (-s) = -phi h s := by
    intro s
    have := hyp s 0
    rw [h0, sub_zero] at this
    linarith
  have hadd : ∀ a b, phi h (a + b) = phi h a + phi h b := by
    intro a b
    have := hyp a b
    rw [show -a - b = -(a + b) by ring, hodd] at this
    linarith
  have hsmul : ∀ (n : ℕ) (s : ZMod M), phi h (n • s) = n * phi h s := by
    intro n s
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul, hadd, ih]; push_cast; ring
  have hz : ∀ s, phi h s = 0 := by
    intro s
    have e := hsmul M s
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, h0] at e
    have hM : (M : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne M
    rcases mul_eq_zero.mp e.symm with hc | hc
    · exact absurd hc hM
    · exact hc
  refine ⟨h0, hodd, hadd, hz, ?_⟩
  have e := hz 1
  simp only [phi, mul_one] at e
  exact bracket_inj (sub_eq_zero.mp e)

theorem odd_additive_hyp_witness_thm (M : ℕ) [NeZero M] :
    ∀ a b : ZMod M, phi (1 : (ZMod M)ˣ) a + phi 1 b + phi 1 (-a - b) = 0 :=
  odd_additive_hyp_witness M

theorem odd_additive_hyp_fails_five_thm :
    phi twoFive 1 + phi twoFive 2 + phi twoFive (-1 - 2) ≠ 0 :=
  odd_additive_hyp_fails_five

end AbsoluteGrothendieck.ResiduesAndForms.C.Odd
