import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.BoundedDivision

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.SenOperatorDepthTwo.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h k : ℕ}

theorem exists_rep_eq_sub_one_mul_on_finset {B : ℝ} (hB : 0 ≤ B) (b : Fin h → (Fin h → ℂ_[p]) → ℂ_[p]) (hb : ∀ m, hasBoundedGridCoeffs k B (b m))
    (h1 : ∀ m, b m 1 = 0) (hr : ∀ ζ, IsTorsionGridPoint p k ζ → ∀ l m, (ζ l - 1) * b m ζ = (ζ m - 1) * b l ζ) (S : Finset (Fin h)) :
    ∃ β : (Fin h → ℂ_[p]) → ℂ_[p], hasBoundedGridCoeffs k B β ∧ ∀ ζ, IsTorsionGridPoint p k ζ → ∀ m ∈ S, b m ζ = (ζ m - 1) * β ζ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, hasBoundedGridCoeffs_congr (hasBoundedGridCoeffs_const 0) (by simpa using hB) fun _ _ => rfl, by simp⟩
  | insert m S hm ih =>
    obtain ⟨β, hβ, e⟩ := ih
    obtain ⟨d, hd, e1, e2⟩ := exists_bounded_div_sub_one (hasBoundedGridCoeffs_sub (hb m) (hasBoundedGridCoeffs_sub_one_mul hβ m)) m
    have v1 : ∀ ζ, IsTorsionGridPoint p k ζ → ζ m = 1 → b m ζ = 0 := by
      intro ζ hζ hm1
      by_cases h0 : ζ = 1
      · rw [h0, h1]
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
        have := hr ζ hζ l m
        rw [hm1, sub_self, zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hl)
    have v2 : ∀ ζ, IsTorsionGridPoint p k ζ → ∀ l ∈ S, ζ l ≠ 1 → b m ζ - (ζ m - 1) * β ζ = 0 := by
      intro ζ hζ l hl hl1
      refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hl1)
      rw [mul_sub, hr ζ hζ l m, e ζ hζ l hl]; ring
    refine ⟨fun ζ => β ζ + d ζ, hasBoundedGridCoeffs_add hβ hd, fun ζ hζ l hl => ?_⟩
    dsimp only
    rcases Finset.mem_insert.1 hl with rfl | hl
    · have := e1 ζ hζ
      rw [v1 _ (isTorsionGridPoint_update hζ l (one_pow _)) (Function.update_self ..), Function.update_self] at this
      linear_combination this
    · by_cases hl1 : ζ l = 1
      · rw [e ζ hζ l hl, hl1]; ring
      · rw [e2 ζ hζ fun u hu => v2 _ (isTorsionGridPoint_update hζ m hu) l hl
          (by rwa [Function.update_of_ne (ne_of_mem_of_not_mem hl hm)]), add_zero, e ζ hζ l hl]

theorem rep_unit {B : ℝ} {f : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (s : Fin h → ℂ_[p]) (i : Fin h)
    (t : Fin h → ZMod (p ^ k)) : hasBoundedGridCoeffs k ((∑ j, ‖(s j)⁻¹‖) * B) (fun ζ => (s i)⁻¹ * (gridMonomial ζ (-t) * f ζ)) :=
  hasBoundedGridCoeffs_congr (hasBoundedGridCoeffs_const_mul (hasBoundedGridCoeffs_gridMonomial_mul hf (-t)) (s i)⁻¹) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => ‖(s j)⁻¹‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    (rep_nonneg hf)) fun _ _ => rfl

theorem gridMonomial_neg {ζ : Fin h → ℂ_[p]} (hζ : IsTorsionGridPoint p k ζ) (t : Fin h → ZMod (p ^ k)) :
    gridMonomial ζ (-t) = (gridMonomial ζ t)⁻¹ ∧ gridMonomial ζ t ≠ 0 := by
  have := gridMonomial_add hζ (-t) t
  rw [neg_add_cancel, gridMonomial_zero] at this
  exact ⟨eq_inv_of_mul_eq_one_left this.symm, right_ne_zero_of_mul_eq_one this.symm⟩

theorem contractionCoeffAtRoots_eq (s : Fin h → ℂ_[p]) (q : Fin h → Fin h → ZMod (p ^ k)) (π : Equiv.Perm (Fin h)) (i : Fin h)
    (ζ : Fin h → ℂ_[p]) : contractionCoeffAtRoots p s q π i ζ = s i * gridMonomial ζ (q i) * (ζ (π i) - 1) := rfl

theorem groupRingEvalAtRoots_one (c : (Fin h → ZMod (p ^ k)) → ℂ_[p]) : groupRingEvalAtRoots p c 1 = ∑ a, c a := by
  simp [groupRingEvalAtRoots]

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
