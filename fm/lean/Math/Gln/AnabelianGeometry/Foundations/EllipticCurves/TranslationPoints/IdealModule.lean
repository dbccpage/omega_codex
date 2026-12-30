import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.SlopeIdentities
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Additivity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

def ProductFractionModule (x y : K) (xp yp xt yt : S) : Submodule C.A K :=
  PointFractionModule C x y xp yp ⊔ (PointFractionModule C x y xp yp).map (LinearMap.mulLeft C.A (PointFraction C x y xt yt))

theorem mem_productFractionModule_iff {x y : K} {xp yp xt yt : S} {m : K} :
    m ∈ ProductFractionModule C x y xp yp xt yt ↔ ∃ i₁ ∈ PointFractionModule C x y xp yp, ∃ i₂ ∈ PointFractionModule C x y xp yp,
      i₁ + PointFraction C x y xt yt * i₂ = m := by
  unfold ProductFractionModule
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨i₁, h₁, z, hz, rfl⟩
    obtain ⟨i₂, h₂, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨i₁, h₁, i₂, h₂, rfl⟩
  · rintro ⟨i₁, h₁, i₂, h₂, rfl⟩
    exact ⟨i₁, h₁, _, Submodule.mem_map.mpr ⟨i₂, h₂, rfl⟩, rfl⟩

theorem mem_pointFractionModule_iff {x y : K} {xp yp : S} {m : K} :
    m ∈ PointFractionModule C x y xp yp ↔ ∃ a b : C.A, (a : K) + (b : K) * PointFraction C x y xp yp = m := by
  unfold PointFractionModule
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩; exact ⟨a, b, by rw [← h]; show (a : K) + (b : K) * _ = (a : K) * 1 + (b : K) * _; ring⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, by rw [← h]; show (a : K) * 1 + (b : K) * _ = (a : K) + (b : K) * _; ring⟩


theorem productFractionModule_eq_span {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    {p t : Pt la} {xp yp xt yt xq yq : S} (hp : HasAffineCoordinates₂ p xp yp) (ht : HasAffineCoordinates₂ t xt yt) (hq : HasAffineCoordinates₂ (p + t) xq yq)
    (hbp : IsChordBasePoint C x e xp yp) (hbt : IsChordBasePoint C x e xt yt) (hbq : IsChordBasePoint C x e xq yq) (hx : xp ≠ xt) :
    ProductFractionModule C x y xp yp xt yt = Submodule.span C.A
      {(PointFraction C x y xt yt - PointFraction C x y xp yp) * C.c (xt - xp)⁻¹,
        (PointFraction C x y xt yt - PointFraction C x y xp yp) * C.c (xt - xp)⁻¹ * PointFraction C x y xq yq} := by
  obtain ⟨ip, hip, -⟩ := exists_inv_sub_const_of_isChordBasePoint C H hbp
  obtain ⟨it, hit, -⟩ := exists_inv_sub_const_of_isChordBasePoint C H hbt
  obtain ⟨iq, hiq, -⟩ := exists_inv_sub_const_of_isChordBasePoint C H hbq
  obtain ⟨-, -, -, -, -, -, hxA, -, -, -, hc, -, -, -⟩ := id H
  have hadd := coords_add_chord hp ht hx
  obtain ⟨ex, ey⟩ := coords_unique₂ hq hadd
  have cp := legendre_equation_of_coords hp
  have ct := legendre_equation_of_coords ht
  have egp : PointFraction C x y xp yp = (y + C.c yp) * ip := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hip]
  have egt : PointFraction C x y xt yt = (y + C.c yt) * it := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hit]
  have egq : PointFraction C x y xq yq = (y + C.c yq) * iq := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hiq]
  rw [egp, egt, egq, ey]
  rw [ex] at hiq
  obtain ⟨Ta, Tb, Tc⟩ := fraction_difference_quotient_identities C hc hp ht hx hip hit hiq
  have hd : xt - xp ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hd' : xp - xt ≠ 0 := sub_ne_zero.mpr hx
  have s1 : (xt - xp)⁻¹ * (xt - xp) = 1 := inv_mul_cancel₀ hd
  have s2 : (xt - xp)⁻¹ * (yt - yp) = ((yp - yt) / (xp - xt)) := by field_simp; ring
  have s4 : xp ^ 2 + xp * xt + xt ^ 2 - (1 + la) * (xp + xt) + la = (yp + yt) * ((yp - yt) / (xp - xt)) := by
    field_simp; linear_combination ct - cp
  have S1 := congrArg C.c s1
  have S2 := congrArg C.c s2
  have S4 := congrArg C.c s4
  have cpY := congrArg C.c cp
  simp only [map_mul, map_sub, map_one, map_add, map_pow] at S1 S2 S4 cpY
  set κ := C.c (xt - xp)⁻¹ with hκ
  set Λ := C.c ((yp - yt) / (xp - xt)) with hΛ
  set gp := (y + C.c yp) * ip with hgp
  set gt := (y + C.c yt) * it with hgt
  set gq := (y + C.c (-(((yp - yt) / (xp - xt)) * ((((yp - yt) / (xp - xt)) ^ 2 + (1 + la) - xp - xt) - xp) + yp))) * iq with hgq
  set α := (gt - gp) * κ with hα
  have E1 : α * (gq - Λ) = 1 := by rw [Ta, Tb]; exact Tc
  have E2 : gp = α * (x - C.c xt) - Λ := by
    rw [hα, hgt, hgp]
    linear_combination (-1 : K) * S2 - (y + C.c yp) * ip * S1 - (κ * (y + C.c yt)) * hit + (κ * (y + C.c yp)) * hip
  have E3 : gt = α * (x - C.c xp) - Λ := by
    rw [hα, hgt, hgp]
    linear_combination (-1 : K) * S2 - (y + C.c yt) * it * S1 - (κ * (y + C.c yt)) * hit + (κ * (y + C.c yp)) * hip
  have E4' : (y + C.c yp) * (y + C.c yt) - (C.c yp + C.c yt) * (y + Λ * (x - C.c xp) + C.c yp) =
      (x + (C.c xp + C.c xt - 1 - C.c la)) * (x - C.c xp) * (x - C.c xt) := by
    linear_combination hc - cpY + (x - C.c xp) * S4
  have E4 : gp * gt = (x + C.c (xp + xt - 1 - la)) + C.c (yp + yt) * α := by
    rw [Ta]
    simp only [map_add, map_sub, map_one]
    rw [hgp, hgt]
    linear_combination (ip * it) * E4' + (x + (C.c xp + C.c xt - 1 - C.c la)) * ((x - C.c xt) * it) * hip +
      (x + (C.c xp + C.c xt - 1 - C.c la)) * hit
  have hΛA : Λ ∈ C.A := const_mem_affine_subring C _
  have hκA : κ ∈ C.A := const_mem_affine_subring C _
  have hTA : x + C.c (xp + xt - 1 - la) ∈ C.A := C.A.add_mem hxA (const_mem_affine_subring C _)
  have hYA : C.c (yp + yt) ∈ C.A := const_mem_affine_subring C _
  have hXt : x - C.c xt + Λ * Λ ∈ C.A := C.A.add_mem (C.A.sub_mem hxA (const_mem_affine_subring C _)) (C.A.mul_mem hΛA hΛA)
  have hXp : x - C.c xp + Λ * Λ ∈ C.A := C.A.add_mem (C.A.sub_mem hxA (const_mem_affine_subring C _)) (C.A.mul_mem hΛA hΛA)
  apply le_antisymm
  · apply sup_le
    · unfold PointFractionModule
      rw [Submodule.span_le]
      rintro z (hz | hz) <;> rw [hz]
      · exact Submodule.mem_span_pair.mpr ⟨⟨-Λ, C.A.neg_mem hΛA⟩, 1, by
          show -Λ * α + (1 : K) * (α * gq) = 1
          linear_combination E1⟩
      · rw [egp]
        exact Submodule.mem_span_pair.mpr ⟨⟨x - C.c xt + Λ * Λ, hXt⟩, ⟨-Λ, C.A.neg_mem hΛA⟩, by
          show (x - C.c xt + Λ * Λ) * α + -Λ * (α * gq) = gp
          linear_combination (-1 : K) * E2 - Λ * E1⟩
    · rw [Submodule.map_le_iff_le_comap]
      unfold PointFractionModule
      rw [Submodule.span_le]
      rintro z (hz | hz) <;> rw [hz] <;> simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      · rw [egt, mul_one]
        exact Submodule.mem_span_pair.mpr ⟨⟨x - C.c xp + Λ * Λ, hXp⟩, ⟨-Λ, C.A.neg_mem hΛA⟩, by
          show (x - C.c xp + Λ * Λ) * α + -Λ * (α * gq) = gt
          linear_combination (-1 : K) * E3 - Λ * E1⟩
      · rw [egt, egp]
        exact Submodule.mem_span_pair.mpr ⟨⟨C.c (yp + yt) - (x + C.c (xp + xt - 1 - la)) * Λ,
          C.A.sub_mem hYA (C.A.mul_mem hTA hΛA)⟩, ⟨x + C.c (xp + xt - 1 - la), hTA⟩, by
          show (C.c (yp + yt) - (x + C.c (xp + xt - 1 - la)) * Λ) * α + (x + C.c (xp + xt - 1 - la)) * (α * gq) = gt * gp
          linear_combination (-1 : K) * E4 + (x + C.c (xp + xt - 1 - la)) * E1⟩
  · rw [Submodule.span_le]
    rintro z (hz | hz) <;> rw [hz]
    · rw [SetLike.mem_coe, mem_productFractionModule_iff]
      refine ⟨-(κ * gp), (mem_pointFractionModule_iff C).mpr ⟨⟨0, C.A.zero_mem⟩, ⟨-κ, C.A.neg_mem hκA⟩, by
          rw [egp]; show (0 : K) + -κ * gp = -(κ * gp); ring⟩,
        κ, (mem_pointFractionModule_iff C).mpr ⟨⟨κ, hκA⟩, ⟨0, C.A.zero_mem⟩, by show κ + (0 : K) * _ = κ; ring⟩, ?_⟩
      rw [egt]
      linear_combination (-1 : K) * hα
    · rw [SetLike.mem_coe, mem_productFractionModule_iff]
      refine ⟨1 - Λ * κ * gp, (mem_pointFractionModule_iff C).mpr ⟨⟨1, C.A.one_mem⟩, ⟨-(Λ * κ), C.A.neg_mem (C.A.mul_mem hΛA hκA)⟩, by
          rw [egp]; show (1 : K) + -(Λ * κ) * gp = 1 - Λ * κ * gp; ring⟩,
        Λ * κ, (mem_pointFractionModule_iff C).mpr ⟨⟨Λ * κ, C.A.mul_mem hΛA hκA⟩, ⟨0, C.A.zero_mem⟩, by
          show Λ * κ + (0 : K) * _ = Λ * κ; ring⟩, ?_⟩
      rw [egt]
      linear_combination (-1 : K) * E1 - Λ * hα


theorem pointFraction_difference_quotient_identities {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    {p t : Pt la} {xp yp xt yt xq yq : S} (hp : HasAffineCoordinates₂ p xp yp) (ht : HasAffineCoordinates₂ t xt yt) (hq : HasAffineCoordinates₂ (p + t) xq yq)
    (hbp : IsChordBasePoint C x e xp yp) (hbt : IsChordBasePoint C x e xt yt) (hbq : IsChordBasePoint C x e xq yq) (hx : xp ≠ xt) :
    ∃ ip it iq : K, (x - C.c xp) * ip = 1 ∧ ‖ip‖ ≤ 1 ∧ (x - C.c xt) * it = 1 ∧ ‖it‖ ≤ 1 ∧
      (x - C.c xq) * iq = 1 ∧ ‖iq‖ ≤ 1 ∧
      (PointFraction C x y xt yt - PointFraction C x y xp yp) * C.c (xt - xp)⁻¹ = (y + C.c ((yp - yt) / (xp - xt)) * (x - C.c xp) + C.c yp) * ip * it ∧
      PointFraction C x y xq yq - C.c ((yp - yt) / (xp - xt)) = (y - C.c ((yp - yt) / (xp - xt)) * (x - C.c xp) - C.c yp) * iq ∧
      (PointFraction C x y xt yt - PointFraction C x y xp yp) * C.c (xt - xp)⁻¹ * (PointFraction C x y xq yq - C.c ((yp - yt) / (xp - xt))) = 1 := by
  obtain ⟨ip, hip, hipn⟩ := exists_inv_sub_const_of_isChordBasePoint C H hbp
  obtain ⟨it, hit, hitn⟩ := exists_inv_sub_const_of_isChordBasePoint C H hbt
  obtain ⟨iq, hiq, hiqn⟩ := exists_inv_sub_const_of_isChordBasePoint C H hbq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hc, -, -, -⟩ := id H
  have hadd := coords_add_chord hp ht hx
  obtain ⟨ex, ey⟩ := coords_unique₂ hq hadd
  have egp : PointFraction C x y xp yp = (y + C.c yp) * ip := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hip]
  have egt : PointFraction C x y xt yt = (y + C.c yt) * it := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hit]
  have egq : PointFraction C x y xq yq = (y + C.c yq) * iq := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hiq]
  have hiq' := hiq
  rw [ex] at hiq'
  obtain ⟨Ta, Tb, Tc⟩ := fraction_difference_quotient_identities C hc hp ht hx hip hit hiq'
  refine ⟨ip, it, iq, hip, hipn, hit, hitn, hiq, hiqn, ?_, ?_, ?_⟩
  · rw [egt, egp]; exact Ta
  · rw [egq, ey]; exact Tb
  · rw [egt, egp, egq, ey, Ta, Tb]; exact Tc

theorem dominant_coeff_sub_const {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    {xp yp : S} (hb : IsChordBasePoint C x e xp yp) :
    (∀ j, ‖C.co (x - C.c xp) j (-(2 * e j : ℤ))‖ = 1) ∧ (∀ j i, ‖C.co (x - C.c xp) j i‖ ≤ 1) ∧
      ∀ j i, i < -(2 * e j : ℤ) → ‖C.co (x - C.c xp) j i‖ ≤ ρ₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, hx1, -, -, htx, -, hlead⟩ := H
  obtain ⟨hx0, he, -⟩ := hb
  have : IsUltrametricDist S := C.toLr.ul.1
  have hco : ∀ j n, C.co (x - C.c xp) j n = C.co x j n - (if n = 0 then xp else 0) := by
    intro j n; rw [map_sub, Pi.sub_apply, Pi.sub_apply, C.cs]
  have hxc : ∀ j n, ‖C.co x j n‖ ≤ 1 := fun j n => (C.nr x 1 zero_le_one).1 hx1 j n
  refine ⟨fun j => ?_, fun j i => ?_, fun j i hi => ?_⟩
  · by_cases hj : e j = 0
    · have h00 : (-(2 * e j : ℤ)) = 0 := by simp [hj]
      rw [hco, h00, if_pos rfl, norm_sub_rev]; exact he j hj
    · have hne0 : (-(2 * e j : ℤ)) ≠ 0 := by omega
      rw [hco, if_neg hne0, sub_zero]; exact hlead j (Nat.pos_of_ne_zero hj)
  · rw [hco]; split_ifs
    · exact ultrametric_norm_sub_le_of_le₈ (hxc j i) hx0
    · rw [sub_zero]; exact hxc j i
  · have hi0 : i ≠ 0 := by omega
    rw [hco, if_neg hi0, sub_zero]; exact htx j i hi

end D
end PadicSections.G.LocalCurveModels
