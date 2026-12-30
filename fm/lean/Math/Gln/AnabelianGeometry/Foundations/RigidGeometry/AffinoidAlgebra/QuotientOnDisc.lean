import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.BoundedSeriesPreparation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.UnitNonvanishing
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.LeadingCoefficient
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.PoleOrderBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section S
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)

theorem co_mul_eq_sum_Icc {x y : K} {j : Fin (r + 1)} {a b : ℤ} (hx : ∀ i < a, L.co x j i = 0)
    (hy : ∀ i < b, L.co y j i = 0) (n : ℤ) :
    L.co (x * y) j n = ∑ i ∈ Finset.Icc a (n - b), L.co x j i * L.co y j (n - i) := by
  have h := L.mu x y j n
  refine h.unique (hasSum_sum_of_ne_finset_zero fun i hi => ?_)
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hi | hi
  · rw [hx i hi, zero_mul]
  · rw [hy (n - i) (by omega), mul_zero]

theorem co_mul_mem_subring {x y : K} {j : Fin (r + 1)} {a b : ℤ} (hx : ∀ i < a, L.co x j i = 0)
    (hy : ∀ i < b, L.co y j i = 0) (S : Subring ℂ_[l]) (hxs : ∀ i, L.co x j i ∈ S)
    (hys : ∀ i, L.co y j i ∈ S) (n : ℤ) : L.co (x * y) j n ∈ S := by
  rw [co_mul_eq_sum_Icc L hx hy n]
  exact S.sum_mem fun i _ => S.mul_mem (hxs i) (hys _)

theorem sum_Icc_eq_coeff_mk_mul_mk (u v : ℤ → ℂ_[l]) (n : ℕ) :
    ∑ i ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 0), u i * v ((n : ℤ) - i) =
      PowerSeries.coeff n (PowerSeries.mk (fun m : ℕ => u m) * PowerSeries.mk (fun m : ℕ => v m)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  refine Finset.sum_nbij' (fun i => i.toNat) (fun i => (i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_coe] at hi
    simp only [Finset.mem_coe, Finset.mem_range]; omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi
    simp only [Finset.mem_coe, Finset.mem_Icc]; omega
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_coe] at hi; omega
  · intro i hi; simp
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_coe] at hi
    have e1 : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi.1
    have e2 : (((n - i.toNat : ℕ)) : ℤ) = (n : ℤ) - i := by omega
    rw [e1, e2]

theorem exists_co_eq_of_bounded_seq (j : Fin (r + 1)) (s : ℕ → ℂ_[l]) (hs : ∃ B : ℝ, ∀ n, ‖s n‖ ≤ B) :
    ∃ Y : K, ∀ n : ℤ, L.co Y j n = if 0 ≤ n then s n.toNat else 0 := by
  obtain ⟨B, hB⟩ := hs
  set f : LaurentCoefficientFamily r ℂ_[l] := fun j' n => if j' = j ∧ 0 ≤ n then s n.toNat else 0 with hf
  have hco : L.co (L.of f) = f := by
    refine co_of_eq_of_bounded L f ⟨max B 0, fun j' i => ?_⟩ (fun j' => tendsto_atBot_zero_of_eventually_zero _ 0 (fun i hi => ?_))
    · simp only [hf]; split_ifs
      · exact (hB _).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
    · simp only [hf]; rw [if_neg (by omega)]
  refine ⟨L.of f, fun n => ?_⟩
  rw [hco]; simp [hf]
end S

section S2
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)

theorem co_quotient_eq_coeff_on_disc (j : Fin (r + 1)) {x2 G E : K} (hu : IsUnit x2) (hE : E * x2 = G)
    (h2 : ∀ i < (0 : ℤ), L.co x2 j i = 0) (hG : ∀ i < (0 : ℤ), L.co G j i = 0)
    (P : Polynomial ℂ_[l]) (H u v : PowerSeries ℂ_[l]) (hv : ∃ B : ℝ, ∀ n, ‖PowerSeries.coeff n v‖ ≤ B)
    (hH : ∃ B : ℝ, ∀ n, ‖PowerSeries.coeff n H‖ ≤ B) (huv : u * v = 1)
    (hx2 : PowerSeries.mk (fun n : ℕ => L.co x2 j n) = (P : PowerSeries ℂ_[l]) * u)
    (hGs : PowerSeries.mk (fun n : ℕ => L.co G j n) = (P : PowerSeries ℂ_[l]) * H) :
    ∀ n : ℤ, L.co E j n = if 0 ≤ n then PowerSeries.coeff n.toNat (H * v) else 0 := by
  obtain ⟨Bv, hBv⟩ := hv
  obtain ⟨BH, hBH⟩ := hH
  obtain ⟨Y, hY⟩ := exists_co_eq_of_bounded_seq L j (fun n => PowerSeries.coeff n (H * v))
    ⟨max BH 0 * max Bv 0, norm_coeff_mul_le₂ (le_max_right _ _) (le_max_right _ _)
      (fun n => (hBH n).trans (le_max_left _ _)) (fun n => (hBv n).trans (le_max_left _ _))⟩
  have hYn : ∀ i < (0 : ℤ), L.co Y j i = 0 := fun i hi => by rw [hY, if_neg (by omega)]
  have hYx : L.co (Y * x2) j = L.co G j := by
    funext n
    by_cases hn : n < 0
    · rw [Q.coeff_mul_eq_zero_of_lt_add L hYn h2 n (by omega), hG n hn]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
      rw [co_mul_eq_sum_Icc L hYn h2, sum_Icc_eq_coeff_mk_mul_mk]
      have e1 : PowerSeries.mk (fun k : ℕ => L.co Y j k) = H * v := by
        ext k; rw [PowerSeries.coeff_mk, hY, if_pos (by omega)]; simp
      have e2 : L.co G j m = PowerSeries.coeff m (PowerSeries.mk fun n : ℕ => L.co G j n) := by
        rw [PowerSeries.coeff_mk]
      rw [e1, hx2, e2, hGs]
      congr 1
      calc H * v * (↑P * u) = ↑P * H * (u * v) := by ring
        _ = _ := by rw [huv, mul_one]
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
  have hz : L.co ((Y - E) * x2) j = 0 := by
    rw [sub_mul, map_sub, hE, Pi.sub_apply, hYx, sub_self]
  have h3 := co_mul_eq_zero_of_left L w j hz
  rw [mul_assoc, hw, mul_one, map_sub, Pi.sub_apply] at h3
  intro n
  have h4 := congrFun h3 n
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h4
  rw [← h4, hY]
end S2
end PadicSections.G.LocalCurveModels
