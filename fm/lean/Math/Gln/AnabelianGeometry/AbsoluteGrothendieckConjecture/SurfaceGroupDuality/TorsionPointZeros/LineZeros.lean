import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.PolynomialFactors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.DominantTerm

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Polynomial

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [DecidableEq K]

theorem false_of_many_zeros_on_line (p : ℕ) (hp : p.Prime) {r ρ : ℝ} (hr : r < 1) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hpr : ‖(p : K)‖ ≤ r) {d : ℕ} (f : (Fin d →₀ ℕ) → K) (ms : Fin d →₀ ℕ) (hf0 : f ms ≠ 0)
    (hfle : ∀ m : Fin d →₀ ℕ, ‖f m‖ ≤ ‖f ms‖) (e : Fin d → ℕ)
    (hW : ∀ m : Fin d →₀ ℕ, ‖f m‖ = ‖f ms‖ → m ≠ ms →
      ∑ i : Fin d, p ^ e i * ms i < ∑ i : Fin d, p ^ e i * m i)
    (c : Fin d → K) (hc : ∀ i : Fin d, ‖c i - 1‖ ≤ r) (T : Finset K)
    (hT : T.card = ∑ i : Fin d, p ^ e i * ms i + 1) (hTn : ∀ t ∈ T, ‖t‖ ≤ ρ)
    (hz : ∀ t ∈ T, HasSum (fun m : Fin d →₀ ℕ =>
      f m * ∏ i : Fin d, (c i * (1 + t) ^ (p ^ e i) - 1) ^ m i) 0) : False := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hpr
  have hM : 0 < ‖f ms‖ := norm_pos_iff.mpr hf0
  set N := ∑ i : Fin d, p ^ e i * ms i with hN
  set P : (Fin d →₀ ℕ) → K[X] := fun m => ∏ i : Fin d, (C (c i) * (1 + X) ^ (p ^ e i) - 1) ^ m i with hP
  have hPe : ∀ (m : Fin d →₀ ℕ) (t : K),
      (P m).eval t = ∏ i : Fin d, (c i * (1 + t) ^ (p ^ e i) - 1) ^ m i := by
    intro m t; simp [P, eval_prod]
  have hPn : ∀ m : Fin d →₀ ℕ, isNearMonomial r (∑ i : Fin d, p ^ e i * m i) (P m) := fun m =>
    nr_prod hr0 hr.le _ _ _ fun i _ =>
      isNearMonomial_pow hr0 hr.le (nr_factor hr.le p hp hpr (e i) (hc i)) (m i)
  have hTne : T.Nonempty := by rw [← Finset.card_pos, hT]; omega
  set L : (Fin d →₀ ℕ) → K := fun m => dividedDifference₂ T (fun x : K => (P m).eval x) with hL
  have hg : HasSum (fun m : Fin d →₀ ℕ => f m * L m) 0 := by
    have h := hasSum_sum (s := T) (fun t ht => (hz t ht).mul_right ((∏ y ∈ T.erase t, (t - y))⁻¹))
    simp only [zero_mul, Finset.sum_const_zero] at h
    have heq : (fun m : Fin d →₀ ℕ => f m * L m) = fun b : Fin d →₀ ℕ => ∑ i ∈ T,
        (f b * ∏ j : Fin d, (c j * (1 + i) ^ (p ^ e j) - 1) ^ b j) * (∏ y ∈ T.erase i, (i - y))⁻¹ := by
      funext m
      simp only [L, dividedDifference₂, Finset.mul_sum, hPe]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [heq]; exact h
  have hsv := fun j : ℕ => dividedDifference_pow_zero_one_or_small ρ hρ0 hρ.le T hTne hTn j
  have hLam := fun m : Fin d →₀ ℕ => lam_nr hρ0 hρ.le hr0 T hTne hTn (hPn m)
  have hsplit : ∀ m : Fin d →₀ ℕ, ‖L m‖ ≤ max ‖dividedDifference₂ T (fun x : K => x ^ (∑ i : Fin d, p ^ e i * m i))‖ r := by
    intro m
    have h := hLam m
    have : L m = dividedDifference₂ T (fun x : K => x ^ (∑ i : Fin d, p ^ e i * m i)) +
        (L m - dividedDifference₂ T (fun x : K => x ^ (∑ i : Fin d, p ^ e i * m i))) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl h)
  have hL1 : ∀ m : Fin d →₀ ℕ, ‖L m‖ ≤ 1 := fun m =>
    (hsplit m).trans (max_le (svP_le hρ.le (hsv _)) hr.le)
  have hLms : ‖L ms‖ = 1 := by
    have h1 : dividedDifference₂ T (fun x : K => x ^ N) = 1 := (hsv N).2.1 (by rw [hT])
    have h2 := hLam ms
    rw [← hN, h1] at h2
    have : L ms = 1 + (L ms - 1) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, max_eq_left (h2.trans hr.le)]
    rw [norm_one]; exact ne_of_gt (h2.trans_lt hr)
  refine hasSum_ne (fun m : Fin d →₀ ℕ => f m * L m) ms ?_ ?_ hg
  · simp only [norm_mul, hLms, mul_one]; exact hM
  · intro m hm
    simp only [norm_mul, hLms, mul_one]
    rcases (hfle m).lt_or_eq with h | h
    · calc ‖f m‖ * ‖L m‖ ≤ ‖f m‖ * 1 := mul_le_mul_of_nonneg_left (hL1 m) (norm_nonneg _)
        _ < ‖f ms‖ := by rw [mul_one]; exact h
    · have hw := hW m h hm
      have h3 : ‖L m‖ ≤ max ρ r := (hsplit m).trans (max_le_max ((hsv _).2.2 (by rw [hT]; omega)) le_rfl)
      rw [h]
      calc ‖f ms‖ * ‖L m‖ ≤ ‖f ms‖ * max ρ r := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ < ‖f ms‖ * 1 := mul_lt_mul_of_pos_left (max_lt hρ hr) hM
        _ = ‖f ms‖ := mul_one _

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
