import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.GreenForm

namespace FormsAsCovers.Infinity.Thom

open Newton Finset

variable {n : ℕ} {F : Forms n} {x : Point n}

theorem quot_spec {R : Type*} [CommRing R] (z h : R) (k) :
    ∑ a ∈ antidiagonal k, (z - h) ^ a.1 * (-h) ^ a.2 = (k + 1) • (-h) ^ k + z * quot z h k := by
  induction k with
  | zero => simp [quot]
  | succ k i =>
    simp only [Nat.sum_antidiagonal_succ, pow_succ' (z - h), mul_assoc, ← mul_sum, i, quot]; ring

theorem IsFlat.potentialAt_eq (f : IsFlat F) (hx : x ∈ dom n) {k M} (l : scale k < rho x) (g : k ≤ M) :
    potentialAt M F x = potentialAt k F x := by
  induction M, g using Nat.le_induction with
  | base => rfl
  | succ M g i =>
    have := (outer_potential_succ M).2 F (zoom (scale M)⁻¹ x) hx (by
      rw [rho_zoom (inv_pos.2 (scale_pos M)).le, one_lt_inv_mul₀ (scale_pos M)]; exact (scale_le g).2.trans_lt l)
    rw [← i, ← sub_eq_zero, ← Forms.sub_apply, ← f.kappa_eq, kappa, Module.End.mul_apply, dil_apply]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, f.dil] at this ⊢
    rw [this, map_zero]

end FormsAsCovers.Infinity.Thom
