import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.TwistedDerivations

noncomputable section
namespace AbsoluteGrothendieck.W80.Ker
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

theorem twisted_derivation_polynomial_sum {L R : Type} [Field L] [Field R] (ψ : L →+* R) (E : L → R)
    (hadd : ∀ a b, E (a + b) = E a + E b) (hmul : ∀ a b, E (a * b) = ψ a * E b + ψ b * E a)
    (c : ℕ → L) (hc : ∀ n, E (c n) = 0) (s : Finset ℕ) (x : L) :
    E (∑ n ∈ s, c n * x ^ n) = ψ (∑ n ∈ s, c n * n * x ^ (n - 1)) * E x := by
  have hp : ∀ n : ℕ, E (x ^ n) = n * ψ x ^ (n - 1) * E x := fun n => by
    induction n with
    | zero =>
      have := hmul 1 1
      simp only [mul_one, map_one, one_mul] at this
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linear_combination -this
    | succ n ih =>
      rw [pow_succ, hmul, ih, map_pow]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel]; push_cast; ring
  have := map_sum (AddMonoidHom.mk' E hadd) (fun n => c n * x ^ n) s
  simp only [AddMonoidHom.mk'_apply] at this
  rw [this, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hmul, hc, hp, map_mul, map_mul, map_natCast, map_pow ψ x (n - 1)]
  ring

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem bounded_derivation_eq_zero_of_const_and_vars (S : gaussFieldSetting p CC) (ψ : S.FF →+* CC) (E : S.FF → CC)
    (hadd : ∀ a b, E (a + b) = E a + E b) (hmul : ∀ a b, E (a * b) = ψ a * E b + ψ b * E a) (M : ℝ)
    (hM : ∀ a : S.FF, ‖E a‖ ≤ M * ‖(a : CC)‖) (hC : ∀ a : S.FF, (a : CC) ∈ S.C' → E a = 0)
    (hy : ∀ (a : S.FF) (j : Fin S.g), (a : CC) = S.y j → E a = 0) (a : S.FF) : E a = 0 := by
  classical
  have hle : ∀ a ∈ S.FF0, a ∈ S.FF := fun a ha => coe_FF0_subset_FF S ha
  have h0 : ∀ a (ha : a ∈ S.FF0), E ⟨a, hle a ha⟩ = 0 := by
    have := bounded_twisted_derivation_eq_zero_of_generators _ S.FF0 S.FF0_eq (fun a => if h : a ∈ S.FF then E ⟨a, h⟩ else 0)
      (fun a => if h : a ∈ S.FF then ψ ⟨a, h⟩ else 0) (fun a => if h : a ∈ S.FF then ψ ⟨a, h⟩ else 0) M
      (fun a ha b hb => by
        simp only [dif_pos (hle a ha), dif_pos (hle b hb), dif_pos (hle _ (add_mem ha hb))]
        exact hadd ⟨a, hle a ha⟩ ⟨b, hle b hb⟩)
      (fun a ha b hb => by
        simp only [dif_pos (hle a ha), dif_pos (hle b hb), dif_pos (hle _ (mul_mem ha hb))]
        exact hmul ⟨a, hle a ha⟩ ⟨b, hle b hb⟩)
      (fun a ha h => by
        simp only [dif_pos (hle a ha)]
        exact (map_ne_zero ψ).2 fun h' => h (congrArg Subtype.val h'))
      (fun a ha => by simp only [dif_pos (hle a ha)]; exact hM _)
      (by simp only [dif_pos S.FF.one_mem]; exact hC _ S.C'.one_mem)
      (by
        rintro a (ha | ⟨j, rfl⟩)
        · simp only [dif_pos (hle a (C'_le_FF0 S ha))]; exact hC _ ha
        · simp only [dif_pos (hle _ (gaussVariable_mem_FF0 S j))]; exact hy _ j rfl)
    intro a ha
    simpa only [dif_pos (hle a ha)] using this a ha
  let x : S.FF := ⟨S.x, generator_x_mem_FF S⟩
  have hx : E x = 0 := by
    have h1 := twisted_derivation_polynomial_sum ψ E hadd hmul (fun n => ⟨_, hle _ (S.F_coeff n).1⟩) (fun n => h0 _ (S.F_coeff n).1)
      S.F.support x
    have h2 : ∑ n ∈ S.F.support, (⟨_, hle _ (S.F_coeff n).1⟩ : S.FF) * x ^ n = ⟨0, hle _ S.FF0.zero_mem⟩ := by
      apply Subtype.ext
      push_cast
      have := S.F_root
      rwa [Polynomial.eval_eq_sum] at this
    rw [h2, h0 _ S.FF0.zero_mem] at h1
    refine (mul_eq_zero.1 h1.symm).resolve_left ((map_ne_zero ψ).2 fun h => de_ne_zero_of_charZero S ?_)
    have h3 := congrArg Subtype.val h
    push_cast at h3
    rw [gaussFieldSetting.de, Polynomial.derivative_eval]
    exact h3
  obtain ⟨P, hP, ha⟩ := exists_polynomial_eval_x_of_mem_FF S a a.2
  have h1 := twisted_derivation_polynomial_sum ψ E hadd hmul (fun n => ⟨_, hle _ (hP n)⟩) (fun n => h0 _ (hP n)) P.support x
  rw [hx, mul_zero] at h1
  rw [← h1]
  congr 1
  apply Subtype.ext
  push_cast
  rw [ha, Polynomial.eval_eq_sum]
  rfl

end AbsoluteGrothendieck.W80.Ker
end
