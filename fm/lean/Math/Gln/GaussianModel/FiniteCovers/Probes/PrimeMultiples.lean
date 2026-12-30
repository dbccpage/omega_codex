import Gln.GaussianModel.FiniteCovers.Probes.Average

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {w : ℕ} {p q : Nat.Primes} {a b b' t η R δ : ℝ}

theorem Plane.van_pair (P : Plane L Z) (ne : p ≠ q) (x : 0 ≤ a) (y : 0 ≤ b) :
    P.van w (P.primeSum (.single p a + .single q b)) = P.mult w p a ⊓ P.mult w q b := by
  rw [mult, mult, ← P.van_add w (P.regular_prime ..) (P.regular_prime ..) (P.coprime_prime ne ..), primeSum,
    Finsupp.sum_add_index' (by simp) fun _ _ _ => add_smul ..]
  simp [prime, x, y]

namespace Marking

theorem multiples_le_V (M : Marking P) (n : 0 < w) {s : Nat.Primes →₀ ℝ} (p : 0 ≤ s) (l : w + t ≤ s.degree) : M.multiples w s ≤ M.V w t := by
  refine le_trans ?_ (le_reg _ t)
  split_ifs with a b
  · exact le_top
  · have := P.rk_van n (P.regular_primeSum p)
    rw [P.integral_primeSum p, max_eq_right (by linarith)] at this
    exact inf_le_right.trans (show P.van w (P.primeSum s) ≤ ⊥ by simpa [n.ne'] using this)
  · exact M.multiples_le_span p (by linarith)

variable (M : Marking P) (m : mass M.ψ < w)
include m

theorem pair_le_V (ne : p ≠ q) (x : 0 ≤ a) (y : 0 ≤ b) (l : w + t ≤ a + b) : M.poly w ⊓ (P.mult w p a ⊓ P.mult w q b) ≤ M.V w t := by
  rw [← P.van_pair ne x y, Plane.primeSum, ← multiples]
  exact M.multiples_le_V (M.width_pos m) (add_nonneg (by simpa) (by simpa)) (by simpa)

theorem excess_V_inf_mult (ne : p ≠ q) (x : 0 ≤ a) (y : 0 ≤ b') (k : b' ≤ b) (l : a + b ≤ w + t) :
    w * exc (M.V w t ⊓ M.poly w ⊓ (P.mult w p a ⊓ P.mult w q b')) (P.mult w q b) = (b - b') * M.law.real (Ici t) := by
  have e {b} (y : 0 ≤ b) (l : a + b ≤ w + t) : w * rk (M.V w t ⊓ M.poly w ⊓ (P.mult w p a ⊓ P.mult w q b)) =
      (∫ x, max (x - t) 0 ∂M.law) + (w + t - (a + b)) * M.law.real (Ici t) := by
    simpa [P.van_pair ne x y] using (M.free_zero m).rk_V (t := t) (s := .single p a + .single q b) (add_nonneg (by simpa) (by simpa)) (by simpa)
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc _ (_ ⊓ _), inf_assoc (P.mult w p a), inf_eq_right.2 (P.mult_anti w q k)]
  linarith [e y (by linarith), e (y.trans k) l]

theorem exists_nearBoundedHeightSubbundle_le_V (c : NearBoundedHeightSubbundle R δ (M.poly w)) (e : 0 ≤ η) (k : ℕ) (l : k * η ≤ w + t) :
    ∃ Ξ ≤ M.V w t, NearBoundedHeightSubbundle (k * R) (k * δ) Ξ ∧ k * η * M.law.real (Ici (t + η)) ≤ w * rk Ξ := by
  obtain ⟨p, q, ne⟩ := exists_pair_ne Nat.Primes
  suffices ∃ Ξ ≤ M.V w t, Ξ ≤ P.mult w q (w + t - k * η) ∧ NearBoundedHeightSubbundle (k * R) (k * δ) Ξ ∧ k * η * M.law.real (Ici (t + η)) ≤ w * rk Ξ from
    this.imp fun _ h => ⟨h.1, h.2.2⟩
  induction k with
  | zero => exact ⟨⊥, bot_le, bot_le, .of_isBundle_of_height_le (Class.bot _) (by simp) (by simp), by simp⟩
  | succ k ih =>
    push_cast at l ⊢
    obtain ⟨Ξ, a, b, d, r⟩ := ih (by linarith)
    have x : 0 ≤ (k + 1) * η := by positivity
    have y := sub_nonneg.2 l
    have n := P.neutral_of_const (Class.inf _ (P.const_mult w p ((k + 1) * η)) (P.const_mult w q (w + t - (k + 1) * η)))
    have key := M.excess_V_inf_mult m (t := t + η) (b := w + t - k * η) ne x y (by linarith) (by linarith)
    refine ⟨M.poly w ⊓ (P.mult w p ((k + 1) * η) ⊓ P.mult w q (w + t - (k + 1) * η)) ⊔ Ξ, sup_le ?_ a,
      sup_le (inf_le_right.trans inf_le_right) (b.trans (P.mult_anti w q (by linarith))),
      ((c.inf (.of_isBundle_of_height_le n.1 n.2.le le_rfl)).sup d).mono (by linarith) (by linarith), ?_⟩
    · exact M.pair_le_V m ne x y (add_sub_cancel ..).ge
    have := mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_inf_right (P.mult w p ((k + 1) * η) ⊓ P.mult w q (w + t - (k + 1) * η))
      (inf_le_right (a := M.V w (t + η)) (b := M.poly w))) b) (Nat.cast_nonneg (α := ℝ) w)
    rw [key, exc] at this; linarith

end Marking
end FiniteCoverTheory
