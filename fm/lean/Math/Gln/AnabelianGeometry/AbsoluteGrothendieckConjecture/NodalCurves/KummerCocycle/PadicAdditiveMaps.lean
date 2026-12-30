import Mathlib

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_padicInt_of_compatible_residues (a : ∀ m : ℕ, ZMod (p ^ m))
    (h : ∀ m : ℕ, ZMod.castHom (pow_dvd_pow p m.le_succ) (ZMod (p ^ m)) (a (m + 1)) = a m) :
    ∃ x : ℤ_[p], ∀ m : ℕ, PadicInt.toZModPow m x = a m := by
  have hi : ∀ i : ℕ, (p : ℤ) ^ i ∣ ((a (i + 1)).val : ℤ) - ((a i).val : ℤ) := by
    intro i
    have key : (((a i).val : ℤ) : ZMod (p ^ i)) = (((a (i + 1)).val : ℤ) : ZMod (p ^ i)) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_val, ← h i]
      rfl
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 key
    push_cast at h2
    exact h2
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun i => ((a i).val : ℤ)) p hi), fun m => ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => ((a i).val : ℤ)) p hi m]
  push_cast
  exact ZMod.natCast_zmod_val (a m)

theorem padicInt_additive_eq_mul_apply_one₂ (f : ℤ_[p] → ℤ_[p]) (hf : Continuous f) (hadd : ∀ u v : ℤ_[p], f (u + v) = f u + f v)
    (u : ℤ_[p]) : f u = u * f 1 := by
  have h0 : f 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linear_combination -this
  have hn : ∀ n : ℕ, f n = n * f 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ k ih => rw [Nat.cast_succ, hadd, ih]; ring
  have hc : Continuous fun v : ℤ_[p] => v * f 1 := continuous_id.mul continuous_const
  exact congrFun ((PadicInt.denseRange_natCast).equalizer hf hc (funext hn)) u

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
