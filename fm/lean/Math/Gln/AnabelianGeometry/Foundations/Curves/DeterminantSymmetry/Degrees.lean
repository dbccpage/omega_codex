import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.ProductIdentity
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem unitDivisorProduct_mem_of_values_mem (u : C.CurvePlace₂ → Ωˣ) (a : Ωˣ) (d : C.Dv → Ω) (L : IntermediateField K Ω) (Y : C.Dv)
    (h : d (2 • C.κ - (C.κ + Y)) * (UnitDivisorProduct u (C.κ + Y) : Ω) = a * d (C.κ + Y))
    (hm : d (C.κ - Y) ≠ 0) (hmL : d (C.κ - Y) ∈ L) (hpL : d (C.κ + Y) ∈ L)
    (haL : ((a * (UnitDivisorProduct u C.κ)⁻¹ : Ωˣ) : Ω) ∈ L) : (UnitDivisorProduct u Y : Ω) ∈ L := by
  have hk : 2 • C.κ - (C.κ + Y) = C.κ - Y := by rw [two_nsmul]; abel
  rw [hk, unitDivisorProduct_add, Units.val_mul] at h
  have e1 : (UnitDivisorProduct u C.κ : Ω) * ((UnitDivisorProduct u C.κ)⁻¹ : Ωˣ) - 1 = 0 := by
    rw [Units.mul_inv]; ring
  have heq : (UnitDivisorProduct u Y : Ω) =
      ((a * (UnitDivisorProduct u C.κ)⁻¹ : Ωˣ) : Ω) * d (C.κ + Y) * (d (C.κ - Y))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hm, Units.val_mul]
    linear_combination (((UnitDivisorProduct u C.κ)⁻¹ : Ωˣ) : Ω) * h -
      (UnitDivisorProduct u Y : Ω) * d (C.κ - Y) * e1
  rw [heq]
  exact mul_mem (mul_mem haL hpL) (inv_mem hmL)

theorem mem_intermediateField_of_mul_self_eq_one (L : IntermediateField K Ω) (x : Ω) (hx : x * x = 1) : x ∈ L := by
  rcases mul_self_eq_one_iff.1 hx with h | h
  · rw [h]; exact one_mem L
  · rw [h]; exact neg_mem (one_mem L)

theorem degHom_pnt (hdeg : ∀ V : C.CurvePlace₂, V.deg = 1) (V : C.CurvePlace₂) : B.degHom Ω C.F (C.pnt V) = 1 := by
  change B.HDiv.deg (Finsupp.single V 1) = 1
  rw [PadicSections.G.RiemannRochInterpolation.deg_single, hdeg V]
  simp

theorem degHom_nInf (hdeg : ∀ V : C.CurvePlace₂, V.deg = 1) (N : ℤ) : B.degHom Ω C.F (C.nInf N) = N := by
  unfold Cv.nInf
  rw [map_zsmul]
  have := degHom_pnt hdeg C.inf
  unfold Cv.pnt at this
  rw [this]
  simp

theorem degHom_sum_pnt (hdeg : ∀ V : C.CurvePlace₂, V.deg = 1) (Q : ℕ → C.CurvePlace₂) (j : ℕ) :
    B.degHom Ω C.F (∑ i ∈ Finset.range j, C.pnt (Q i)) = j := by
  rw [map_sum]
  simp [degHom_pnt hdeg]

end PadicSections.G.ThetaVarieties
