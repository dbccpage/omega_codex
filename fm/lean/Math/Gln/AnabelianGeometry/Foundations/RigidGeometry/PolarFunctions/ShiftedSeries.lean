import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.PolarOrderOnDisc
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.OrderCancellation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
namespace LaurentSeriesAtDisc
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1))

theorem co_pt (j' : Fin (r + 1)) (z : S) (n : ℤ) :
    L.co (L.pt j' z) j n = (if n = 0 then 1 else 0) - (if j = j' ∧ n = -1 then z else 0) := by
  set g : LaurentCoefficientFamily r S := Pi.single j' (Pi.single (-1) z) with hg
  have hex : ∃ x, L.co x = g := by
    refine (L.rg g).2 ⟨⟨max ‖z‖ 0, fun j'' i => ?_⟩, fun j'' => ?_⟩
    · by_cases hj : j'' = j'
      · subst hj; simp only [g, Pi.single_eq_same]
        by_cases hi : i = -1
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      · simp [g, Pi.single_eq_of_ne hj]
    · refine (tendsto_const_nhds (x := (0 : S))).congr' ?_
      filter_upwards [eventually_lt_atBot (-1 : ℤ)] with i hi
      by_cases hj : j'' = j'
      · subst hj; simp [g, Pi.single_eq_of_ne hi.ne]
      · simp [g, Pi.single_eq_of_ne hj]
  have hco : L.co (L.of g) = g := Classical.epsilon_spec hex
  show L.co (1 - L.of g) j n = _
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, hco, UnitCoefficientShift.co_one]
  congr 1
  by_cases hj : j = j'
  · subst hj
    simp only [g, Pi.single_eq_same, true_and]
    by_cases hn : n = -1
    · subst hn; simp
    · simp [Pi.single_eq_of_ne hn, hn]
  · simp [g, Pi.single_eq_of_ne hj, hj]

theorem hasPolarOrderLe_pt_self (z : S) : HasPolarOrderLe L j (L.pt j z) 1 := by
  intro n hn; rw [co_pt, if_neg (by omega), if_neg (by omega)]; simp

theorem hasPolarOrderLe_pt_of_ne {j' : Fin (r + 1)} (hj : j ≠ j') (z : S) : HasPolarOrderLe L j (L.pt j' z) 0 := by
  intro n hn; rw [co_pt, if_neg (by omega), if_neg (fun h => hj h.1)]; simp

theorem lam_pt_same (z : S) : Lam L j 1 (L.pt j z) = PowerSeries.X - PowerSeries.C z := by
  ext q
  simp only [Lam, PowerSeries.coeff_mk, co_pt, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C]
  rcases q with _ | _ | q
  · simp
  · simp
  · simp only [Nat.cast_add, Nat.cast_one]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem lam_pt_other {j' : Fin (r + 1)} (hj : j ≠ j') (z : S) : Lam L j 0 (L.pt j' z) = 1 := by
  ext q
  by_cases hq : q = 0
  · subst hq; simp [Lam, co_pt, hj]
  · simp [Lam, co_pt, hj, hq, PowerSeries.coeff_one]

theorem lam_shift {x : K} {a b : ℕ} (ha : HasPolarOrderLe L j x a) (hb : HasPolarOrderLe L j x b) :
    PowerSeries.X ^ b * Lam L j a x = PowerSeries.X ^ a * Lam L j b x := by
  ext q
  simp only [PowerSeries.coeff_X_pow_mul', Lam, PowerSeries.coeff_mk]
  split_ifs with h1 h2 h2
  · congr 1; push_cast [h1, h2]; ring
  · rw [hb _ (by push_cast [h1]; omega)]
  · rw [ha _ (by push_cast [h2]; omega)]
  · rfl
end LaurentSeriesAtDisc
end PadicSections.G.LocalCurveModels
