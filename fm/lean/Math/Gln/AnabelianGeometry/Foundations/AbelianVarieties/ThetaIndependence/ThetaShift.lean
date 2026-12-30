import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaShiftCharacter

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem chi_add {y : T.M} (hy : y ∈ T.Λ) (X Y : T.M) :
    T.χx y (X + Y) = T.χx y X * T.χx y Y := by
  simp only [ThetaVarietyData.χx, dif_pos hy, ThetaVarietyData.χv, map_add, toMul_add, Units.val_mul]

theorem chi_ne (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx
  split_ifs with hy
  · exact Units.ne_zero _
  · exact one_ne_zero

theorem cx_ne_zero (y : T.M) : T.cx y ≠ 0 := by
  unfold ThetaVarietyData.cx
  split_ifs with hy
  · exact Units.ne_zero _
  · exact one_ne_zero

theorem theta_shift {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) (Y y : T.M) (hy : y ∈ T.Λ) :
    T.ϑ (Y + y) = T.cx y * T.χx y Y * T.ϑ Y := by
  have := hT.o1 Y ⟨y, hy⟩
  simpa [ThetaVarietyData.cx, ThetaVarietyData.χx, dif_pos hy] using this

theorem phi_shift {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) (m : ℕ) (A₀ b c X : T.M) (hb : m • b ∈ T.Λ) (hc : m • c ∈ T.Λ) :
    T.ϑ (m • (X + c) + A₀ + b) / T.χx (m • b) (X + c) =
      (T.cx (m • c) * T.χx (m • c) (m • X + A₀)) *
        (T.ee m c b * (T.ϑ (m • X + A₀ + b) / T.χx (m • b) X)) := by
  have e1 : m • (X + c) + A₀ + b = (m • X + A₀ + b) + m • c := by rw [smul_add]; abel
  rw [e1, theta_shift T hT _ _ hc, chi_add T hc, chi_add T hb]
  unfold ThetaVarietyData.ee
  have h1 := chi_ne T (m • b) X
  have h2 := chi_ne T (m • b) c
  field_simp

end PadicSections.G.ThetaShiftCharacter
