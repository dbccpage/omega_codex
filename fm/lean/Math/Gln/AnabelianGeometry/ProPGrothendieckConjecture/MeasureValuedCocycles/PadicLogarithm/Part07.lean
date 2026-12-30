import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

private theorem wt_mul (N : ℕ) [NeZero N] (a b : ZMod N) : (N : ℤ) * wt N a b = a.val + b.val + (-(a + b)).val := by
  have h : N ∣ a.val + b.val + (-(a + b)).val := by
    rw [← ZMod.natCast_eq_zero_iff]; simp
  unfold wt
  exact_mod_cast Nat.mul_div_cancel' h

private theorem wt_neg (N : ℕ) [NeZero N] (a : ZMod N) (h : a ≠ 0) : ((-a).val : ℤ) = N - a.val := by
  rw [ZMod.neg_val, if_neg h, Nat.cast_sub (ZMod.val_lt a).le]

theorem weight_reflection_identity : WeightReflectionIdentity := by
  intro N _
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine ⟨fun a b ha hb hc => mul_left_cancel₀ hN ?_, fun u h => ?_⟩
  · have e : -(-a + -b) = a + b := by ring
    rw [mul_add, wt_mul, wt_mul, e, wt_neg N a ha, wt_neg N b hb, wt_neg N _ hc]; ring
  · have hu : ∀ a : ZMod N, a ≠ 0 → (u : ZMod N) * a ≠ 0 := fun a ha e => ha ((Units.mul_right_eq_zero u).1 e)
    let δ : ZMod N →+ ℤ := AddMonoidHom.mk' (fun a => ((u : ZMod N) * a).val - a.val) fun a b => by
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      by_cases hc : a + b = 0
      · obtain rfl : b = -a := (neg_eq_of_add_eq_zero_right hc).symm
        rw [hc, mul_neg, wt_neg N a ha, wt_neg N _ (hu a ha)]; simp
      have := congrArg ((N : ℤ) * ·) (h a b ha hb hc)
      simp only [wt_mul] at this
      rw [← mul_add, wt_neg N _ hc, wt_neg N _ (hu _ hc)] at this
      linarith
    have h1 : (N : ℤ) * δ 1 = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
    have h2 : (((u : ZMod N) * 1).val : ℤ) - (1 : ZMod N).val = 0 := (mul_eq_zero.1 h1).resolve_left hN
    rw [mul_one, sub_eq_zero, Nat.cast_inj] at h2
    exact Units.ext (ZMod.val_injective N h2)
end ProPGrothendieck.MeasureValuedCocycles
