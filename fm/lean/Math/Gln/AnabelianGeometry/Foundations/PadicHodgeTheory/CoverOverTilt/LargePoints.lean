import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.RatioOfReadings
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.LargeCoordinate
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.Part02
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.ClassToPoint
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.RationalMapStatement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
section U
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem mem_nearOriginSubgroup_of_one_lt_norm₂ {t : S} (ht : ‖t‖ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {q : Pt t} {x y : S} (h : HasAffineCoordinates₂ q x y)
    (hx : 1 < ‖x‖) (hr : 1 ≤ ρ ^ 2 * ‖x‖) : q ∈ NearOriginSubgroup t ρ := by
  have hy3 := norm_sq_eq_norm_cube_on_legendre ht (legendre_equation_of_coords₂ h) hx
  have hx0 : 0 < ‖x‖ := lt_trans zero_lt_one hx
  have hsq : ‖x‖ ^ 2 ≤ (ρ * ‖y‖) ^ 2 := by
    rw [mul_pow, hy3]; nlinarith [pow_pos hx0 2]
  have hd : ‖x‖ ≤ ρ * ‖y‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _)) two_ne_zero).1 hsq
  exact mem_nearOriginSubgroup_of_one_lt_norm h hx hd

theorem one_le_sq_mul_norm_of_norm_le {t : S} (ht : ‖t‖ ≤ 1) {ρ : ℝ} {R : Pt t} {X Y : S} (h : HasAffineCoordinates₂ R X Y) (hX : 1 < ‖X‖)
    (hXY : ‖X‖ ≤ ρ * ‖Y‖) : 1 ≤ ρ ^ 2 * ‖X‖ := by
  have hy3 := norm_sq_eq_norm_cube_on_legendre ht (legendre_equation_of_coords₂ h) hX
  have hX0 : 0 < ‖X‖ := lt_trans zero_lt_one hX
  have h1 : ‖X‖ ^ 2 ≤ ρ ^ 2 * ‖X‖ ^ 3 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hXY 2
    rw [mul_pow, hy3] at this; exact this
  have h2 : ‖X‖ ^ 2 * 1 ≤ ‖X‖ ^ 2 * (ρ ^ 2 * ‖X‖) := by nlinarith
  exact le_of_mul_le_mul_left h2 (pow_pos hX0 2)

theorem point_ne_zero_of_coordinates {t : S} {q : Pt t} {x y : S} (h : HasAffineCoordinates₂ q x y) : q ≠ 0 := by
  obtain ⟨_, rfl⟩ := h; exact fun h => by cases h

theorem exists_injective_points_norm_le [IsAlgClosed S] {t : S} (h2 : (2 : S) ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1) {x₀ : S}
    (hx : 1 < ‖x₀‖) : ∃ f : ℕ → Pt t, Function.Injective f ∧ ∀ n, ∃ x y, HasAffineCoordinates₂ (f n) x y ∧ ‖x₀‖ ≤ ‖x‖ := by
  have hy : ∀ n : ℕ, ∃ y : S, y ^ 2 = x₀ ^ (n + 1) * (x₀ ^ (n + 1) - 1) * (x₀ ^ (n + 1) - t) :=
    fun n => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose y hy using hy
  let f : ℕ → Pt t := fun n => WeierstrassCurve.Affine.Point.some _ _ (legendre_nonsingular_of_equation₂ h2 h0 h1 (hy n))
  have hf : ∀ n, HasAffineCoordinates₂ (f n) (x₀ ^ (n + 1)) (y n) := fun n => ⟨_, rfl⟩
  refine ⟨f, fun n m e => ?_, fun n => ⟨_, _, hf n, ?_⟩⟩
  · have := (coords_unique₂ (hf n) (e ▸ hf m)).1
    have h' := congrArg norm this
    rw [norm_pow, norm_pow] at h'
    have := (pow_right_inj₀ (lt_trans zero_lt_one hx) (ne_of_gt hx)).1 h'
    omega
  · rw [norm_pow]; exact le_self_pow₀ hx.le (by omega)

theorem exists_not_mem_finite_of_injective {α : Type} {f : ℕ → α} (hf : Function.Injective f) {F : Set α} (hF : F.Finite) :
    ∃ n, f n ∉ F := by
  obtain ⟨z, ⟨n, rfl⟩, hz⟩ := ((Set.infinite_range_of_injective hf).sdiff hF).nonempty
  exact ⟨n, hz⟩

theorem norm_le_one_of_norm_sub_lt_one {z c : S} (h : ‖z - c‖ < 1) (hc : ‖c‖ ≤ 1) : ‖z‖ ≤ 1 := by
  have e : z = (z - c) + c := by ring
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hc)

theorem norm_legendre_cubic_le_one {t X : S} (ht : ‖t‖ ≤ 1) (hX : ‖X‖ ≤ 1) : ‖X * (X - 1) * (X - t)‖ ≤ 1 := by
  have h1 : ‖X - 1‖ ≤ 1 := (norm_sub_le_max_of_ultrametric₂ _ _).trans (max_le hX (by rw [norm_one]))
  have h2 : ‖X - t‖ ≤ 1 := (norm_sub_le_max_of_ultrametric₂ _ _).trans (max_le hX ht)
  rw [norm_mul, norm_mul]
  calc ‖X‖ * ‖X - 1‖ * ‖X - t‖ ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by ring

end U
end PadicSections.G.LocalCurveModels
