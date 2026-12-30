import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.DitheredReadings
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.Shtuka₂.Count
open FiniteCoverTheory.Flags Real Equiv

theorem ncard_le_of_equiv {Ω A E : Type} [Finite A] [Finite E] (e : Ω ≃ A × E) (P : A → Set E) {η : ℝ}
    (h : ∀ a, ((P a).ncard : ℝ) ≤ η * Nat.card E) {s : Set Ω} (k : ∀ x ∈ s, (e x).2 ∈ P (e x).1) :
    (s.ncard : ℝ) ≤ η * Nat.card Ω := by
  have := Fintype.ofFinite A
  have l := Nat.card_le_card_of_injective (fun x : s => (⟨(e x).1, (e x).2, k x x.2⟩ : Σ a, P a)) fun x y h =>
    Subtype.ext (e.injective (congrArg (fun z : Σ a, P a => (z.1, z.2.1)) h))
  rw [Nat.card_sigma] at l
  simp only [Nat.card_coe_set_eq] at l
  grw [l, Nat.cast_sum, Finset.sum_le_sum fun a _ => h a]
  simp [Nat.card_congr e, mul_left_comm]

theorem val_div {N A G : ℕ} [NeZero N] (h : N = A * G) (w : ℤ) : (((w : ZMod N).val / A : ℕ) : ℤ) = w / A % G := by
  have A0 : (0 : ℤ) < A := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => NeZero.ne N (by simp [h, e]))
  rw [Int.natCast_div, ZMod.val_intCast, h, Nat.cast_mul, Int.emod_def, Int.emod_def, mul_assoc,
    Int.sub_mul_ediv_left _ _ A0.ne', Int.ediv_ediv_of_nonneg A0.le]

end FiniteCoverTheory.Shtuka₂.Count
