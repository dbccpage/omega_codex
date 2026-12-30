import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.SmallTranslation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

def ClosedUnitBallSubring₄ (S : Type) [NormedField S] [IsUltrametricDist S] : Subring S where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

section G1Q
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem mem_closedUnitBallSubring₂ {z : S} : z ∈ ClosedUnitBallSubring₄ S ↔ ‖z‖ ≤ 1 := Iff.rfl

theorem norm_y_le_one_of_norm_x_le_one {la : S} {p : Pt la} {x y : S} (hla : ‖la‖ = 1) (hp : HasAffineCoordinates₂ p x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  have e := legendre_equation_of_coords hp
  have hxO : x ∈ ClosedUnitBallSubring₄ S := hx
  have hlO : la ∈ ClosedUnitBallSubring₄ S := hla.le
  have hf : x * (x - 1) * (x - la) ∈ ClosedUnitBallSubring₄ S := by aesop
  have h2 : ‖y‖ ^ 2 ≤ 1 := by rw [← norm_pow, e]; exact hf
  nlinarith [norm_nonneg y]

theorem norm_cubic_derivative_eq_one {la x : S} (hla : ‖la‖ = 1) (hla1 : ‖la - 1‖ = 1) (hx : ‖x‖ ≤ 1)
    (hf : ‖x * (x - 1) * (x - la)‖ < 1) : ‖3 * x ^ 2 - 2 * (1 + la) * x + la‖ = 1 := by
  have hxO : x ∈ ClosedUnitBallSubring₄ S := hx
  have hlO : la ∈ ClosedUnitBallSubring₄ S := hla.le
  have h1 : ‖x - 1‖ ≤ 1 := (show x - 1 ∈ ClosedUnitBallSubring₄ S by aesop)
  have h2 : ‖x - la‖ ≤ 1 := (show x - la ∈ ClosedUnitBallSubring₄ S by aesop)
  rw [norm_mul, norm_mul] at hf
  rcases hx.lt_or_eq with hx' | hx'
  · have hb : ‖3 * x - 2 * (1 + la)‖ ≤ 1 := (show 3 * x - 2 * (1 + la) ∈ ClosedUnitBallSubring₄ S by aesop)
    rw [show 3 * x ^ 2 - 2 * (1 + la) * x + la = la + x * (3 * x - 2 * (1 + la)) by ring,
      ultrametric_norm_add_eq_of_norm_lt, hla]
    rw [hla, norm_mul]
    calc ‖x‖ * ‖3 * x - 2 * (1 + la)‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hx'
  rcases h1.lt_or_eq with h1' | h1'
  · have hb : ‖3 * x + 1 - 2 * la‖ ≤ 1 := (show 3 * x + 1 - 2 * la ∈ ClosedUnitBallSubring₄ S by aesop)
    rw [show 3 * x ^ 2 - 2 * (1 + la) * x + la = (1 - la) + (x - 1) * (3 * x + 1 - 2 * la) by ring,
      ultrametric_norm_add_eq_of_norm_lt, norm_sub_rev, hla1]
    rw [norm_sub_rev, hla1, norm_mul]
    calc ‖x - 1‖ * ‖3 * x + 1 - 2 * la‖ ≤ ‖x - 1‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h1'
  rcases h2.lt_or_eq with h2' | h2'
  · have hb : ‖3 * x + la - 2‖ ≤ 1 := (show 3 * x + la - 2 ∈ ClosedUnitBallSubring₄ S by aesop)
    rw [show 3 * x ^ 2 - 2 * (1 + la) * x + la = la * (la - 1) + (x - la) * (3 * x + la - 2) by ring,
      ultrametric_norm_add_eq_of_norm_lt, norm_mul, hla, hla1, one_mul]
    rw [norm_mul la (la - 1), hla, hla1, one_mul, norm_mul]
    calc ‖x - la‖ * ‖3 * x + la - 2‖ ≤ ‖x - la‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h2'
  exfalso
  rw [hx', h1', h2'] at hf
  norm_num at hf

theorem steepChord_point_near_origin {la m x x₂ y X Y : S} {δ : ℝ} (hla : ‖la‖ = 1) (hx : ‖x‖ ≤ 1) (hx2 : ‖x₂‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hm : 1 < ‖m‖) (hδ : 1 ≤ δ * ‖m‖) (hX : X = m ^ 2 + (1 + la) - x - x₂)
    (hY : Y = -(m * (X - x) + y)) : 1 < ‖X‖ ∧ ‖X‖ ≤ δ * ‖Y‖ := by
  have hxO : x ∈ ClosedUnitBallSubring₄ S := hx
  have hx2O : x₂ ∈ ClosedUnitBallSubring₄ S := hx2
  have hlO : la ∈ ClosedUnitBallSubring₄ S := hla.le
  have hc : ‖(1 + la) - x - x₂‖ ≤ 1 := (show (1 + la) - x - x₂ ∈ ClosedUnitBallSubring₄ S by aesop)
  have hm0 : 0 ≤ ‖m‖ := norm_nonneg m
  have hm2 : 1 < ‖m‖ ^ 2 := by nlinarith
  have hm3 : 1 < ‖m‖ ^ 3 := by nlinarith
  have hXn : ‖X‖ = ‖m‖ ^ 2 := by
    rw [hX, show m ^ 2 + (1 + la) - x - x₂ = m ^ 2 + ((1 + la) - x - x₂) by ring,
      ultrametric_norm_add_eq_of_norm_lt (by rw [norm_pow]; linarith), norm_pow]
  have hXx : ‖X - x‖ = ‖m‖ ^ 2 := by
    rw [sub_eq_add_neg, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_neg, hXn]; linarith), hXn]
  have hYn : ‖Y‖ = ‖m‖ ^ 3 := by
    rw [hY, norm_neg, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_mul, hXx]; nlinarith), norm_mul, hXx]; ring
  refine ⟨by rw [hXn]; exact hm2, ?_⟩
  rw [hXn, hYn]
  calc ‖m‖ ^ 2 = ‖m‖ ^ 2 * 1 := (mul_one _).symm
    _ ≤ ‖m‖ ^ 2 * (δ * ‖m‖) := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = δ * ‖m‖ ^ 3 := by ring

end G1Q
end PadicSections.G.LocalCurveModels
