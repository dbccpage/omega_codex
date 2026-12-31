import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.PrincipalUnitNorms

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ}

theorem st_noRoot [CharZero K] {p : ℕ} [Fact p.Prime] {Z : Fin g → MvPowerSeries (Fin g) K}
    (hZ : Coord Z) {E ps : MvPowerSeries (Fin g) K} (hE : constantCoeff E = 1)
    (hp : E ^ p = subst Z ps) (hn : ∀ y : MvPowerSeries (Fin g) K, IsInUnitTateAlgebra y → E ≠ subst Z y) :
    (∀ y : MvPowerSeries (Fin g) K, IsInUnitTateAlgebra y → y ^ p ≠ ps) ∧ constantCoeff ps = 1 := by
  have hs := hZ.hasSubst
  have h0 := hZ.1
  have pp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have cps : constantCoeff ps = 1 := by
    have h := congrArg constantCoeff hp
    rw [map_pow, hE, one_pow, constantCoeff_subst_of_zero h0] at h
    exact h.symm
  refine ⟨fun y hy hyp => ?_, cps⟩
  have hY : (subst Z y) ^ p = E ^ p := by rw [hp, ← hyp, subst_pow hs]
  have cY : constantCoeff (subst Z y) = constantCoeff y := constantCoeff_subst_of_zero h0 y
  have hζ : (constantCoeff y) ^ p = 1 := by
    have h := congrArg constantCoeff hY
    rw [map_pow, map_pow, cY, hE, one_pow] at h
    exact h
  have hζ0 : constantCoeff y ≠ 0 := by
    intro h; rw [h, zero_pow pp] at hζ; exact zero_ne_one hζ
  have hE0 : constantCoeff E ≠ 0 := by rw [hE]; exact one_ne_zero
  have hw1 : constantCoeff (C (constantCoeff y)⁻¹ * subst Z y * E⁻¹) = 1 := by
    rw [map_mul, map_mul, constantCoeff_C, cY, MvPowerSeries.constantCoeff_inv, hE, inv_one,
      mul_one, inv_mul_cancel₀ hζ0]
  have hwp : (C (constantCoeff y)⁻¹ * subst Z y * E⁻¹) ^ p = 1 := by
    rw [mul_pow, mul_pow, hY, ← map_pow, inv_pow, hζ, inv_one, map_one, one_mul, ← mul_pow,
      MvPowerSeries.mul_inv_cancel E hE0, one_pow]
  have hw := st_eq_one_of_pow pp hw1 hwp
  have hEq : E = subst Z (C (constantCoeff y)⁻¹ * y) := by
    rw [subst_C_mul hs]
    calc E = (C (constantCoeff y)⁻¹ * subst Z y * E⁻¹) * E := by rw [hw, one_mul]
      _ = C (constantCoeff y)⁻¹ * subst Z y := by
        rw [mul_assoc _ E⁻¹, MvPowerSeries.inv_mul_cancel E hE0, mul_one]
  exact hn _ ((isInUnitTateAlgebra_C _).mul hy) hEq

end

end AbsoluteGrothendieck.UltrametricPolydiscs
