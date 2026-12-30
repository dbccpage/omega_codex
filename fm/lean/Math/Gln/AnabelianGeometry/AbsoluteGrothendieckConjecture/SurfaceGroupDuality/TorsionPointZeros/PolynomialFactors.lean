import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.DividedDifferencePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.SmallPolynomials

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Polynomial

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem nr_factor {r : ℝ} (hr : r ≤ 1) (p : ℕ) (hp : p.Prime) (hpr : ‖(p : K)‖ ≤ r) (e : ℕ) {c : K}
    (hc : ‖c - 1‖ ≤ r) : isNearMonomial r (p ^ e) (C c * (1 + X) ^ (p ^ e) - 1) := by
  have hn : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hc
  have hE0 : coeffNormsLe r ((1 + X) ^ (p ^ e) - X ^ (p ^ e) - 1 : K[X]) := fun j => by
    by_cases h0 : j = 0
    · subst h0; simp [coeff_one_add_X_pow, coeff_X_pow, coeff_one, Ne.symm hn, hr0]
    · by_cases hjn : j = p ^ e
      · subst hjn; simp [coeff_one_add_X_pow, coeff_X_pow, coeff_one, hp.ne_zero, hr0]
      · have h1 : ((1 + X) ^ (p ^ e) - X ^ (p ^ e) - 1 : K[X]).coeff j = ((p ^ e).choose j : K) := by
          simp [coeff_one_add_X_pow, coeff_X_pow, coeff_one, h0, hjn]
        rw [h1]
        obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_pow hp h0 hjn
        rw [hq, Nat.cast_mul, norm_mul]
        calc ‖(p : K)‖ * ‖(q : K)‖ ≤ r * 1 :=
              mul_le_mul hpr (IsUltrametricDist.norm_natCast_le_one K q) (norm_nonneg _) hr0
          _ = r := mul_one r
  have hc1 : ‖c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (hc.trans hr) le_rfl)
  refine ⟨C (c - 1) * X ^ (p ^ e) + C c * ((1 + X) ^ (p ^ e) - X ^ (p ^ e) - 1) + C (c - 1) * X ^ 0, ?_, ?_⟩
  · rw [map_sub, map_one]; ring
  · exact coeffNormBound_add (coeffNormBound_add (coeffNormBound_C_mul_of_norm_le hc (coeffNormBound_X_pow _)) (coeffNormBound_C_mul_of_norm_le_one hc1 hE0))
      (coeffNormBound_C_mul_of_norm_le hc (coeffNormBound_X_pow 0))

variable [DecidableEq K]

theorem lam_eval (s : Finset K) (P : K[X]) :
    dividedDifference₂ s (fun x : K => P.eval x) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * dividedDifference₂ s (fun x : K => x ^ j) := by
  unfold dividedDifference₂
  simp_rw [eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring

theorem lam_nr {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 ≤ r) (s : Finset K) (hs : s.Nonempty)
    (hn : ∀ x ∈ s, ‖x‖ ≤ ρ) {w : ℕ} {P : K[X]} (hP : isNearMonomial r w P) :
    ‖dividedDifference₂ s (fun x : K => P.eval x) - dividedDifference₂ s (fun x : K => x ^ w)‖ ≤ r := by
  obtain ⟨E, rfl, hE⟩ := hP
  have h1 : dividedDifference₂ s (fun x : K => (X ^ w + E).eval x) =
      dividedDifference₂ s (fun x : K => x ^ w) + dividedDifference₂ s (fun x : K => E.eval x) := by
    rw [← dividedDifference_add]; congr 1; funext x; simp
  rw [h1, add_sub_cancel_left, lam_eval]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun j _ => ?_
  rw [norm_mul]
  calc ‖E.coeff j‖ * ‖dividedDifference₂ s (fun x : K => x ^ j)‖ ≤ r * 1 :=
        mul_le_mul (hE j) (svP_le hρ1 (dividedDifference_pow_zero_one_or_small ρ hρ0 hρ1 s hs hn j)) (norm_nonneg _) hr0
    _ = r := mul_one r

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
