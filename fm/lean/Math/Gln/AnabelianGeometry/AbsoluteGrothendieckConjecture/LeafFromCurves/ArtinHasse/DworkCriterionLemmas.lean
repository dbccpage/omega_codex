import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.RationalNorms

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])

theorem exists_add_pow_eq_add_sq_mul {R : Type*} [CommRing R] (A B : R) (m : ℕ) :
    ∃ Q : R, (A + B) ^ m = A ^ m + (m : R) * A ^ (m - 1) * B + B ^ 2 * Q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨(m : R) * A ^ (m - 1) + Q * (A + B), ?_⟩
    rw [pow_succ, hQ]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem frobenius_norm_coeff_expand_sub_pow_le_inv (V : Polynomial ℤ_[p]) (j : ℕ) :
    ‖(Polynomial.expand ℤ_[p] p V - V ^ p).coeff j‖ ≤ (p : ℝ)⁻¹ := by
  have h0 : Polynomial.map PadicInt.toZMod (Polynomial.expand ℤ_[p] p V - V ^ p) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self]
  have hc : PadicInt.toZMod ((Polynomial.expand ℤ_[p] p V - V ^ p).coeff j) = 0 := by
    rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
  have hk : (Polynomial.expand ℤ_[p] p V - V ^ p).coeff j ∈ RingHom.ker (PadicInt.toZMod (p := p)) :=
    hc
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
  obtain ⟨z, hz⟩ := hk
  rw [hz, norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one z)

theorem coeff_X_pow_mul_lt {R : Type*} [CommRing R] (g : PowerSeries R) {d n : ℕ} (h : n < d) :
    coeff n (X ^ d * g) = 0 := by
  rw [coeff_X_pow_mul']
  exact if_neg (by omega)

theorem norm_coeff_integral_mul_le (S F : PowerSeries ℚ_[p]) (hS : ∀ i, ‖coeff i S‖ ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ i, ‖coeff i F‖ ≤ c) (n : ℕ) : ‖coeff n (S * F)‖ ≤ c := by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun x _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hS _) (hF _) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

end

end AbsoluteGrothendieck.TiltCurvesLeaf
