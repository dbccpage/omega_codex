import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.SteepChord
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section G1Qc
variable {S : Type} [NormedField S] [IsUltrametricDist S]

omit [IsUltrametricDist S] in
theorem chord_y_sub_mul_cube_identity {la x y X Y μ x' y' : S} (hy' : y' = -(μ * (x' - x) + y)) (hμ : μ * (x - X) = y + Y)
    (hN : (x' - x) * (x - X) ^ 2 = 2 * y * Y + X * (3 * x ^ 2 - 2 * (1 + la) * x + la) - x ^ 3 + la * x) :
    (y' - y) * (x - X) ^ 3 = -((y + Y) * (2 * y * Y + X * (3 * x ^ 2 - 2 * (1 + la) * x + la) - x ^ 3 + la * x) +
      2 * y * (x - X) ^ 3) := by
  rw [hy']
  linear_combination (-(x' - x) * (x - X) ^ 2) * hμ + (-(y + Y)) * hN

omit [IsUltrametricDist S] in
theorem chord_y_numerator_expansion {la x y X Y : S} (eY : Y ^ 2 = X * (X - 1) * (X - la)) :
    (y + Y) * (2 * y * Y + X * (3 * x ^ 2 - 2 * (1 + la) * x + la) - x ^ 3 + la * x) + 2 * y * (x - X) ^ 3 =
      Y * (X * (3 * x ^ 2 - 2 * (1 + la) * x + la) + (2 * y ^ 2 - x ^ 3 + la * x)) +
        X ^ 2 * (6 * x * y - 2 * y * (1 + la)) + X * (y * (3 * x ^ 2 - 2 * (1 + la) * x + la) + 2 * y * la - 6 * y * x ^ 2) +
        (y * x ^ 3 + la * x * y) := by
  linear_combination (2 * y) * eY

omit [IsUltrametricDist S] in
theorem chord_x_sub_mul_sq_identity {la x y X Y μ x' : S} (hx' : x' = μ ^ 2 + (1 + la) - x - X) (hμ : μ * (x - X) = y + Y)
    (ey : y ^ 2 = x * (x - 1) * (x - la)) (eY : Y ^ 2 = X * (X - 1) * (X - la)) :
    (x' - x) * (x - X) ^ 2 = 2 * y * Y + X * (3 * x ^ 2 - 2 * (1 + la) * x + la) - x ^ 3 + la * x := by
  rw [hx']
  linear_combination (μ * (x - X) + (y + Y)) * hμ + ey + eY

theorem chord_coeffs_norm_le_one {la x y : S} (hx : x ∈ ClosedUnitBallSubring₄ S) (hy : y ∈ ClosedUnitBallSubring₄ S) (hl : la ∈ ClosedUnitBallSubring₄ S) :
    ‖3 * x ^ 2 - 2 * (1 + la) * x + la‖ ≤ 1 ∧ ‖2 * y‖ ≤ 1 ∧ ‖la * x - x ^ 3‖ ≤ 1 ∧ ‖2 * y ^ 2 - x ^ 3 + la * x‖ ≤ 1 ∧
      ‖6 * x * y - 2 * y * (1 + la)‖ ≤ 1 ∧ ‖y * (3 * x ^ 2 - 2 * (1 + la) * x + la) + 2 * y * la - 6 * y * x ^ 2‖ ≤ 1 ∧
      ‖y * x ^ 3 + la * x * y‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show 3 * x ^ 2 - 2 * (1 + la) * x + la ∈ ClosedUnitBallSubring₄ S by aesop)
  · exact (show 2 * y ∈ ClosedUnitBallSubring₄ S by aesop)
  · exact (show la * x - x ^ 3 ∈ ClosedUnitBallSubring₄ S by aesop)
  · exact (show 2 * y ^ 2 - x ^ 3 + la * x ∈ ClosedUnitBallSubring₄ S by aesop)
  · exact (show 6 * x * y - 2 * y * (1 + la) ∈ ClosedUnitBallSubring₄ S by aesop)
  · exact (show y * (3 * x ^ 2 - 2 * (1 + la) * x + la) + 2 * y * la - 6 * y * x ^ 2 ∈ ClosedUnitBallSubring₄ S by aesop)
  · exact (show y * x ^ 3 + la * x * y ∈ ClosedUnitBallSubring₄ S by aesop)

theorem exists_coords_sub_nearOrigin_norm_sub_le {la : S} (h2 : ‖(2 : S)‖ = 1) (hla : ‖la‖ = 1) {δ : ℝ} {p R : Pt la} {x y X Y : S}
    (hp : HasAffineCoordinates₂ p x y) (hx : ‖x‖ ≤ 1) (hR : HasAffineCoordinates₂ R X Y) (hX : 1 < ‖X‖) (hXY : ‖X‖ ≤ δ * ‖Y‖) :
    ∃ x' y', HasAffineCoordinates₂ (p - R) x' y' ∧ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ := by
  have ey := legendre_equation_of_coords hp
  have eY := legendre_equation_of_coords hR
  have hy := norm_y_le_one_of_norm_x_le_one hla hp hx
  have hYX : ‖Y‖ ^ 2 = ‖X‖ ^ 3 := norm_y_sq_eq_norm_x_cube hla hR hX
  have hXlY : ‖X‖ < ‖Y‖ := by
    by_contra hc'
    have hc := not_lt.1 hc'
    have h1 : ‖Y‖ ^ 2 ≤ ‖X‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    have h2' : ‖X‖ ^ 2 < ‖X‖ ^ 3 := pow_lt_pow_right₀ hX (by norm_num)
    linarith
  have hne : x ≠ X := fun h => by rw [h] at hx; linarith
  have hc := coords_add_chord hp (coords_neg hR) hne
  rw [← sub_eq_add_neg] at hc
  obtain ⟨μ, hμd⟩ : ∃ μ, μ = (y - -Y) / (x - X) := ⟨_, rfl⟩
  rw [← hμd] at hc
  obtain ⟨x', hx'⟩ : ∃ x', x' = μ ^ 2 + (1 + la) - x - X := ⟨_, rfl⟩
  rw [← hx'] at hc
  obtain ⟨y', hy'⟩ : ∃ y', y' = -(μ * (x' - x) + y) := ⟨_, rfl⟩
  rw [← hy'] at hc
  have hd0 : x - X ≠ 0 := sub_ne_zero.2 hne
  have hdn : ‖x - X‖ = ‖X‖ := by
    rw [sub_eq_add_neg, add_comm, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_neg]; linarith), norm_neg]
  have hμ : μ * (x - X) = y + Y := by rw [hμd, sub_neg_eq_add]; field_simp
  have hN := chord_x_sub_mul_sq_identity hx' hμ ey eY
  have hM := (chord_y_sub_mul_cube_identity hy' hμ hN).trans (congrArg Neg.neg (chord_y_numerator_expansion (x := x) (y := y) eY))
  have hXp : 0 < ‖X‖ := by linarith
  have hYp : 0 < ‖Y‖ := by linarith
  have hYb : ‖Y‖ ≤ δ * ‖X‖ ^ 2 := by
    have : ‖Y‖ * ‖Y‖ ≤ (δ * ‖X‖ ^ 2) * ‖Y‖ := by
      calc ‖Y‖ * ‖Y‖ = ‖X‖ ^ 2 * ‖X‖ := by rw [← sq, hYX]; ring
        _ ≤ ‖X‖ ^ 2 * (δ * ‖Y‖) := mul_le_mul_of_nonneg_left hXY (by positivity)
        _ = (δ * ‖X‖ ^ 2) * ‖Y‖ := by ring
    exact le_of_mul_le_mul_right this hYp
  have hxO : x ∈ ClosedUnitBallSubring₄ S := hx
  have hyO : y ∈ ClosedUnitBallSubring₄ S := hy
  have hlO : la ∈ ClosedUnitBallSubring₄ S := hla.le
  obtain ⟨hF, h2y, hr1, hr2, hB, hC, hE⟩ := chord_coeffs_norm_le_one hxO hyO hlO
  have hXF : ‖X * (3 * x ^ 2 - 2 * (1 + la) * x + la)‖ ≤ ‖X‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hF
  refine ⟨x', y', hc, ?_, ?_⟩
  · rw [norm_sub_rev]
    have hNb : ‖2 * y * Y + X * (3 * x ^ 2 - 2 * (1 + la) * x + la) - x ^ 3 + la * x‖ ≤ ‖Y‖ := by
      have hr := hr1
      rw [show 2 * y * Y + X * (3 * x ^ 2 - 2 * (1 + la) * x + la) - x ^ 3 + la * x =
        2 * y * Y + X * (3 * x ^ 2 - 2 * (1 + la) * x + la) + (la * x - x ^ 3) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ?_ (hXF.trans hXlY.le))) (hr.trans (by linarith)))
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h2y
    have e := congrArg norm hN
    rw [norm_mul, norm_pow, hdn] at e
    have : ‖x' - x‖ * ‖X‖ ^ 2 ≤ δ * ‖X‖ ^ 2 := by rw [e]; exact hNb.trans hYb
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [norm_sub_rev]
    have hA : ‖X * (3 * x ^ 2 - 2 * (1 + la) * x + la) + (2 * y ^ 2 - x ^ 3 + la * x)‖ ≤ ‖X‖ := by
      have hr := hr2
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hXF (hr.trans hX.le))
    have hYX1 : ‖X‖ ≤ ‖Y‖ * ‖X‖ := le_mul_of_one_le_left hXp.le (by linarith)
    have hMb : ‖Y * (X * (3 * x ^ 2 - 2 * (1 + la) * x + la) + (2 * y ^ 2 - x ^ 3 + la * x)) +
        X ^ 2 * (6 * x * y - 2 * y * (1 + la)) + X * (y * (3 * x ^ 2 - 2 * (1 + la) * x + la) + 2 * y * la - 6 * y * x ^ 2) +
        (y * x ^ 3 + la * x * y)‖ ≤ ‖Y‖ * ‖X‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
      · rw [norm_mul, norm_pow]
        calc ‖X‖ ^ 2 * ‖6 * x * y - 2 * y * (1 + la)‖ ≤ ‖X‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hB (by positivity)
          _ = ‖X‖ * ‖X‖ := by ring
          _ ≤ ‖Y‖ * ‖X‖ := mul_le_mul_of_nonneg_right hXlY.le hXp.le
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hC).trans hYX1
      · exact hE.trans ((by linarith : (1 : ℝ) ≤ ‖X‖).trans hYX1)
    have e := congrArg norm hM
    rw [norm_mul, norm_pow, hdn, norm_neg] at e
    have : ‖y' - y‖ * ‖X‖ ^ 3 ≤ δ * ‖X‖ ^ 3 := by
      rw [e]
      calc _ ≤ ‖Y‖ * ‖X‖ := hMb
        _ ≤ δ * ‖X‖ ^ 2 * ‖X‖ := mul_le_mul_of_nonneg_right hYb hXp.le
        _ = δ * ‖X‖ ^ 3 := by ring
    exact le_of_mul_le_mul_right this (by positivity)

end G1Qc
end PadicSections.G.LocalCurveModels
