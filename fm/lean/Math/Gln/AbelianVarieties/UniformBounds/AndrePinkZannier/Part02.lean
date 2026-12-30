import Gln.AbelianVarieties.UniformBounds.GaloisLattices
import Gln.AbelianVarieties.UniformBounds.Markings.BlockSum

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P.Cpx
open Matrix SiegelZilberPink AbelianUniformBounds.P.MarkedBlockSum
variable {g g' G : ℕ} {c c' : ℝ} {τ : Pt g} {τ' : Pt g'}
theorem mono (h : Reduced c τ) (c0 : 0 ≤ c') (l : c' ≤ c) : Reduced c' τ :=
  ⟨h.1, fun i => l.trans (h.2.1 i), fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (h.2.2.1 i j), fun m => (mul_le_mul_of_nonneg_right l
    (Finset.sum_nonneg fun i _ => mul_nonneg ((c0.trans l).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩
theorem pos (g : ℕ) : (0 : ℝ) < N.red g := Nat.cast_pos.2 (by unfold N.red; positivity)
theorem up (l : g ≤ G) (h : Reduced (1 / N.red g) τ) : Reduced (1 / N.red G) τ := mono h (one_div_pos.2 (pos G)).le (one_div_le_one_div_of_le (pos g) (Nat.cast_le.2 (by
  unfold N.red
  gcongr <;> omega)))
theorem sum (ε : Fin g ⊕ Fin g' ≃ Fin G) (c0 : 0 ≤ c) (a : Reduced c τ) (b : Reduced c τ') : Reduced c (bl ε ε τ τ') := by
  have e : ∀ p q, bl ε ε τ τ' (ε p) (ε q) = fromBlocks τ 0 0 τ' p q := fun p q => by rw [bl, submatrix_apply, ε.symm_apply_apply, ε.symm_apply_apply]
  refine ⟨sg ε a.1 b.1, ε.surjective.forall.2 fun p => ?_, ε.surjective.forall₂.2 fun p q => ?_, fun m => ?_, ε.surjective.forall₂.2 fun p q => ?_⟩
  · rw [e]
    rcases p with p | p
    exacts [a.2.1 p, b.2.1 p]
  · rw [e, e]
    rcases p with p | p <;> rcases q with q | q
    exacts [a.2.2.1 p q, by simpa using c0.trans (a.2.1 p), by simpa using c0.trans (b.2.1 p), b.2.2.1 p q]
  · rw [blockSum_map ε ε τ τ' Complex.zero_im, dot ε, (vec ε ε _ _ m).1, (vec ε ε _ _ m).2, ← ε.sum_comp, Fintype.sum_sum_type, mul_add]
    simp only [e]
    exact add_le_add (a.2.2.2.1 (m ∘ ε ∘ Sum.inl)) (b.2.2.2.1 (m ∘ ε ∘ Sum.inr))
  · rw [e]
    rcases p with p | p <;> rcases q with q | q
    exacts [a.2.2.2.2 p q, by simp, by simp, b.2.2.2.2 p q]
end AndrePinkZannierTheory.P.Cpx
