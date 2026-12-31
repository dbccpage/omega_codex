import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.FixedPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem exists_point_x_eq_neg_mul_y {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] {la : S}
    (h20 : (2 : S) ≠ 0) (hla : ‖la‖ = 1) (hl1 : la ≠ 1) {w : S} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    ∃ (p : Pt la) (x y : S), HasAffineCoordinates₂ p x y ∧ x = -w * y ∧ 1 < ‖x‖ := by
  have hl0 : la ≠ 0 := by intro h; rw [h, norm_zero] at hla; exact zero_ne_one hla
  set a : ℕ → S := fun n => if n = 0 then w ^ 2 else if n = 1 then -(1 + (1 + la) * w ^ 2) else
    if n = 2 then la * w ^ 2 else 0 with hadef
  have hw2' : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; exact hw2'
  have hlw : ‖(1 + la) * w ^ 2‖ < 1 := by
    rw [norm_mul]
    have : ‖1 + la‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_one, hla, max_self])
    calc ‖1 + la‖ * ‖w ^ 2‖ ≤ 1 * ‖w ^ 2‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hw2
  have ha1n : ‖1 + (1 + la) * w ^ 2‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlw.ne'), norm_one]
    exact max_eq_left hlw.le
  have ha : ∀ n, ‖a n‖ ≤ 1 := by
    intro n; simp only [hadef]; split_ifs
    · exact hw2.le
    · rw [norm_neg, ha1n]
    · rw [norm_mul, hla, one_mul]; exact hw2.le
    · rw [norm_zero]; exact zero_le_one
  have h0 : ‖a 0‖ < 1 := by simp only [hadef, if_pos rfl]; exact hw2
  have h1 : ‖a 1‖ = 1 := by
    have e1 : a 1 = -(1 + (1 + la) * w ^ 2) := by simp [hadef]
    rw [e1, norm_neg, ha1n]
  obtain ⟨s, hs, hfix⟩ := exists_fixedPoint_rootContraction a ha h0 h1
  have hsum := hasSum_zero_of_rootContraction_fixed a ha h0 h1 s hs hfix
  have hfin : HasSum (fun n => a n * s ^ n) (∑ n ∈ Finset.range 3, a n * s ^ n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      have h3 : 3 ≤ n := by simpa using hn
      simp only [hadef]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul])
  have E := hsum.unique hfin
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hadef] at E
  have E' : w ^ 2 - (1 + (1 + la) * w ^ 2) * s + la * w ^ 2 * s ^ 2 = 0 := by
    simp at E; linear_combination -E
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hw0
    have : w ^ 2 = 0 := by linear_combination E'
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hsa : ‖s‖ < 1 := lt_of_le_of_lt hs h0
  have hsn : ‖s‖ = ‖w‖ ^ 2 := by
    have e : s * (1 + (1 + la) * w ^ 2 - la * w ^ 2 * s) = w ^ 2 := by linear_combination -E'
    have hq : ‖la * w ^ 2 * s‖ < 1 := by
      rw [norm_mul, norm_mul, hla, one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hsa.le) hw2
    have hn : ‖1 + (1 + la) * w ^ 2 - la * w ^ 2 * s‖ = 1 := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, ha1n]; exact hq.ne'),
        ha1n, norm_neg]
      exact max_eq_left hq.le
    have := congrArg norm e
    rw [norm_mul, hn, mul_one, norm_pow] at this
    exact this
  refine ⟨_, s⁻¹, -s⁻¹ / w, ⟨legendre_nonsingular_of_equation₂ h20 hl0 hl1 ?_, rfl⟩, ?_, ?_⟩
  · have key : (-s⁻¹ / w) ^ 2 - s⁻¹ * (s⁻¹ - 1) * (s⁻¹ - la) =
        -(w ^ 2 - (1 + (1 + la) * w ^ 2) * s + la * w ^ 2 * s ^ 2) / (w ^ 2 * s ^ 3) := by
      field_simp; ring
    rw [E', neg_zero, zero_div, sub_eq_zero] at key
    exact key
  · field_simp
  · rw [norm_inv, hsn]
    exact (one_lt_inv₀ (by positivity)).2 hw2'

end PadicSections.G.LocalCurveModels
