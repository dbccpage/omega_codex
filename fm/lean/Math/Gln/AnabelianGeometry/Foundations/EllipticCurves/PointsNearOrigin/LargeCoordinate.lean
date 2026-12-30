import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.SmallTranslation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.FixedPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section G1Pt
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem exists_point_norm_x_le_one_norm_y_eq_one [IsAlgClosed S] {la : S} (h2 : ‖(2 : S)‖ = 1) (hla : ‖la‖ = 1) (hla1 : ‖la - 1‖ = 1) :
    ∃ (p : Pt la) (x y : S), HasAffineCoordinates₂ p x y ∧ ‖x‖ ≤ 1 ∧ ‖y‖ = 1 := by
  have h20 : (2 : S) ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hl0 : la ≠ 0 := by intro h; rw [h, norm_zero] at hla; exact zero_ne_one hla
  have hl1 : la ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hla1; exact zero_ne_one hla1
  have key : ∀ c : S, ‖c‖ = 1 → ‖c - 1‖ = 1 → ‖c - la‖ = 1 →
      ∃ (p : Pt la) (x y : S), HasAffineCoordinates₂ p x y ∧ ‖x‖ ≤ 1 ∧ ‖y‖ = 1 := by
    intro c hc hc1 hcl
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_eq_mul_self (c * (c - 1) * (c - la))
    have he : y ^ 2 = c * (c - 1) * (c - la) := by rw [hy]; ring
    refine ⟨_, c, y, ⟨legendre_nonsingular_of_equation₂ h20 hl0 hl1 he, rfl⟩, hc.le, ?_⟩
    have h : ‖y‖ * ‖y‖ = 1 := by rw [← norm_mul, ← hy, norm_mul, norm_mul, hc, hc1, hcl]; ring
    nlinarith [norm_nonneg y]
  have hle : ‖1 + la‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_one, hla, max_self])
  by_cases h1 : ‖1 + la‖ = 1
  · refine key (-1) (by rw [norm_neg, norm_one]) ?_ ?_
    · rw [show (-1 : S) - 1 = -2 by ring, norm_neg, h2]
    · rw [show (-1 : S) - la = -(1 + la) by ring, norm_neg, h1]
  · have hlt : ‖1 + la‖ < 1 := lt_of_le_of_ne hle h1
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : S)
    have hin : ‖i‖ = 1 := by
      have h : ‖i‖ * ‖i‖ = 1 := by rw [← norm_mul, ← hi, norm_neg, norm_one]
      nlinarith [norm_nonneg i]
    have hprod : ‖i - 1‖ * ‖i + 1‖ = 1 := by
      rw [← norm_mul, show (i - 1) * (i + 1) = i * i - 1 by ring, ← hi, show (-1 : S) - 1 = -2 by ring, norm_neg, h2]
    have ha : ‖i - 1‖ ≤ 1 := by
      rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [hin, norm_neg, norm_one, max_self])
    have hb : ‖i + 1‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [hin, norm_one, max_self])
    have ha1 : ‖i - 1‖ = 1 := by nlinarith [norm_nonneg (i - 1), norm_nonneg (i + 1)]
    have hb1 : ‖i + 1‖ = 1 := by nlinarith [norm_nonneg (i - 1), norm_nonneg (i + 1)]
    refine key i hin ha1 ?_
    have e : i - la = (i + 1) + -(1 + la) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hb1]; exact hlt.ne'), hb1, norm_neg]
    exact max_eq_left hlt.le

omit [IsUltrametricDist S] in
theorem mem_nearOriginSubgroup_of_one_lt_norm {la : S} {δ : ℝ} {p : Pt la} {x y : S} (h : HasAffineCoordinates₂ p x y) (hx : 1 < ‖x‖) (hd : ‖x‖ ≤ δ * ‖y‖) :
    p ∈ NearOriginSubgroup la δ := by
  refine AddSubgroup.subset_closure ?_
  intro x' y' h'
  obtain ⟨e1, e2⟩ := coords_unique₂ h h'
  rw [← e1, ← e2]; exact ⟨hx, hd⟩

theorem one_lt_norm_x_of_mem_nearOriginSubgroup [IsAlgClosed S] {la : S} (h2 : ‖(2 : S)‖ = 1) (hla : ‖la‖ = 1) (hla1 : ‖la - 1‖ = 1)
    {p : Pt la} (hp : p ∈ NearOriginSubgroup la 1) (hp0 : p ≠ 0) : ∃ x y, HasAffineCoordinates₂ p x y ∧ 1 < ‖x‖ := by
  obtain ⟨p₀, x₀, y₀, h0, hx0, hy0⟩ := exists_point_norm_x_le_one_norm_y_eq_one h2 hla hla1
  obtain ⟨x₁, y₁, h1, hx1, hy1⟩ := smallTranslationBound_holds S la inferInstance h2 hla hla1 p₀ x₀ y₀ h0 hx0 hy0 p hp
  have hne : p₀ + p ≠ p₀ := fun h => hp0 (by simpa using h)
  obtain ⟨xg, yg, hg, hg1, -⟩ := nearPointDifferenceSize_holds S la inferInstance h2 hla hla1 p₀ (p₀ + p) x₀ y₀ x₁ y₁ h0 h1 hx0 hy0
    hx1 hy1 hne
  refine ⟨xg, yg, ?_, hg1⟩
  rwa [show p₀ + p - p₀ = p by abel] at hg

end G1Pt
end PadicSections.G.LocalCurveModels
