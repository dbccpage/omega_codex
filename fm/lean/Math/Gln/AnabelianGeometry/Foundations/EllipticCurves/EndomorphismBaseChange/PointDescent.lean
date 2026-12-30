import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.EndomorphismBaseChange.PlaceBelow
noncomputable section
open Classical
namespace PadicSections.G.LtL_T1_D
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T1_A
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

section V
variable {F L : Type} [Field F] [Field L]

theorem lt_one_iff' (A : ValuationSubring F) (z : F) : A.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ A := by
  by_cases hz : z = 0
  · simp [hz]
  rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)), not_le]
  simp [hz]

theorem lt_one_comap (φ : F →+* L) (B : ValuationSubring L) (z : F) :
    (B.comap φ).valuation z < 1 ↔ B.valuation (φ z) < 1 := by
  rw [lt_one_iff', lt_one_iff', ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff φ φ.injective]

theorem le_one_comap (φ : F →+* L) (B : ValuationSubring L) (z : F) :
    (B.comap φ).valuation z ≤ 1 ↔ B.valuation (φ z) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]

theorem val_comap_gen (φ : F →+* L) {A : ValuationSubring F} {B : ValuationSubring L} (hBA : B.comap φ = A)
    {z z' : F} (h : A.valuation z = A.valuation z') : B.valuation (φ z) = B.valuation (φ z') := by
  subst hBA
  by_cases hz' : z' = 0
  · rw [hz', map_zero] at h ⊢
    rw [Valuation.zero_iff] at h
    rw [h, map_zero]
  have hz : z ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact hz' ((Valuation.zero_iff _).1 h.symm)
  have h1 : (B.comap φ).valuation (z / z') ≤ 1 := by
    rw [map_div₀, h, div_self ((Valuation.ne_zero_iff _).2 hz')]
  have h2 : (B.comap φ).valuation (z' / z) ≤ 1 := by
    rw [map_div₀, h, div_self ((Valuation.ne_zero_iff _).2 hz')]
  rw [le_one_comap, map_div₀, map_div₀] at h1 h2
  have n1 := (Valuation.ne_zero_iff B.valuation).2 ((map_ne_zero_iff φ φ.injective).2 hz)
  have n2 := (Valuation.ne_zero_iff B.valuation).2 ((map_ne_zero_iff φ φ.injective).2 hz')
  rw [div_le_one₀ (zero_lt_iff.2 n2)] at h1
  rw [div_le_one₀ (zero_lt_iff.2 n1)] at h2
  exact le_antisymm h1 h2

end V

section U
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L]
  [Algebra F L]

theorem val_up (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    {W' : HPlace K L} {W : HPlace κ F} (hW : W'.1.comap (algebraMap F L) = W.1) {X : F} {c : κ}
    (h : Val W X c) : Val W' (algebraMap F L X) (algebraMap κ K c) := by
  show W'.1.valuation (algebraMap F L X - algebraMap K L (algebraMap κ K c)) < 1
  rw [← hc, ← map_sub, ← lt_one_comap, hW]
  exact h

end U

section D
variable {F1 F2 : Type} [Field F1] [Field F2] (φ : F1 →+* F2) {b1 : F1} {b2 : F2}

theorem desc (hb : φ b1 = b2) {u : Pt b2} (hu : HasCoordsIn₂ (Set.range φ) u) :
    ∃ u1 : Pt b1, im b2 (fun x x' => φ x = x') u1 = u := by
  rcases co_cases u with h0 | ⟨X, Y, hXY⟩
  · exact ⟨0, by rw [h0, pointBaseChange_zero]⟩
  obtain ⟨⟨X0, rfl⟩, ⟨Y0, rfl⟩⟩ := hu _ _ hXY
  have hns : (LegendreAffineCurve b1).Nonsingular X0 Y0 := legendre_nonsingular_of_map φ hb (by obtain ⟨h, -⟩ := hXY; exact h)
  exact ⟨Point.some X0 Y0 hns, co_uniq (coords_pointBaseChange φ hb ⟨hns, rfl⟩) hXY⟩

end D
end PadicSections.G.LtL_T1_D
