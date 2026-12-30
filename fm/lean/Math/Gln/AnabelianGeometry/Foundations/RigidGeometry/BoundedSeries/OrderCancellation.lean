import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.DivisionAtZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
namespace BoundedSeriesCancellation
variable {B : Type} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] {z : B} (hz : ‖z‖ < 1)

omit [IsUltrametricDist B] [CompleteSpace B] in
theorem lin_ne_zero (z : B) : lin z ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 1) h
  rw [show lin z = lin z * 1 by ring, coeff_lin_mul] at this
  simp at this

include hz

theorem ev_lin_pow_mul {g : PowerSeries B} (hg : Bd g) (n : ℕ) (hn : 0 < n) : ev z (lin z ^ n * g) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_comm (lin z ^ n) (lin z), mul_assoc, ev_mul hz (Bd_lin z) (Bd_mul (Bd_pow (Bd_lin z) n) hg), ev_lin hz, zero_mul]

theorem exists_not_divisibleByLinearPower {f : PowerSeries B} (hf : Bd f) (hf0 : f ≠ 0) : ∃ n, ¬ DivisibleByLinearPower z n f := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  obtain ⟨C, hC⟩ := hf
  have hbuild : ∀ n, ∃ g : PowerSeries B, (∀ m, ‖PowerSeries.coeff m g‖ ≤ C) ∧ f = lin z ^ n * g := by
    intro n
    induction n with
    | zero => exact ⟨f, hC, by simp⟩
    | succ n ih =>
      obtain ⟨g, hgC, hfg⟩ := ih
      obtain ⟨g', hg', hfg'⟩ := hall (n + 1)
      have e : lin z ^ n * g = lin z ^ n * (lin z * g') := by rw [← hfg, hfg', pow_succ, mul_assoc]
      have e2 : g = lin z * g' := mul_left_cancel₀ (pow_ne_zero _ (lin_ne_zero z)) e
      have hev : ev z g = 0 := by rw [e2, ev_mul hz (Bd_lin z) hg', ev_lin hz, zero_mul]
      obtain ⟨q, hqC, hgq⟩ := div_lin hz hgC hev
      exact ⟨q, hqC, by rw [hfg, hgq, pow_succ, mul_assoc]⟩
  apply hf0
  refine eq_zero_of_forall_linear_pow_dvd z hz (fun n => ?_) C (fun n g C' _ hfg => ?_)
  · obtain ⟨g, hgC, hfg⟩ := hbuild n; exact ⟨g, C, hgC, hfg⟩
  · obtain ⟨g0, hg0C, hfg0⟩ := hbuild n
    have : g = g0 := mul_left_cancel₀ (pow_ne_zero _ (lin_ne_zero z)) (hfg.symm.trans hfg0)
    rw [this]; exact hg0C

theorem dz_of_dz_mul_of_ev_ne_zero {f g : PowerSeries B} (hf : Bd f) (hg : Bd g) (hg0 : ev z g ≠ 0) : ∀ m, DivisibleByLinearPower z m (g * f) → DivisibleByLinearPower z m f := by
  intro m
  induction m generalizing f with
  | zero => intro _; exact ⟨f, hf, by simp⟩
  | succ m ih =>
    intro ⟨g', hg', he⟩
    have hev : ev z (g * f) = 0 := by rw [he]; exact ev_lin_pow_mul hz hg' _ (Nat.succ_pos m)
    rw [ev_mul hz hg hf] at hev
    have hf0 : ev z f = 0 := (mul_eq_zero.1 hev).resolve_left hg0
    obtain ⟨C, hC⟩ := hf
    obtain ⟨q, hqC, hfq⟩ := div_lin hz hC hf0
    have hq : Bd q := ⟨C, hqC⟩
    have e : lin z * (g * q) = lin z * (lin z ^ m * g') := by
      rw [← mul_assoc, mul_comm (lin z) g, mul_assoc, ← hfq, he, pow_succ, mul_comm (lin z ^ m) (lin z), mul_assoc]
    have e2 : g * q = lin z ^ m * g' := mul_left_cancel₀ (lin_ne_zero z) e
    obtain ⟨g'', hg'', hq2⟩ := ih hq ⟨g', hg', e2⟩
    exact ⟨g'', hg'', by rw [hfq, hq2, pow_succ, mul_comm (lin z ^ m) (lin z), mul_assoc]⟩
end BoundedSeriesCancellation
end PadicSections.G.LocalCurveModels
