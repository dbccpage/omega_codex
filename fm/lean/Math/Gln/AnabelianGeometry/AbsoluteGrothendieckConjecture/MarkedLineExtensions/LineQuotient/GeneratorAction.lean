import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.Places

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ac_fixF {O : ValuationSubring Ω} {a b : Ω} (h : IsPlaceOverPoint K O a) (hb : IsAlgebraic K b) (hab : a ≠ b)
    {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : Ine K O γ) {M : ℕ} (hM : 0 < M) {r : Ω}
    (hr : r ^ M = algebraMap (RatFunc K) Ω RatFunc.X - b) : γ r = r :=
  inertia_fixes_root_of_fixed_unit₂ h.2.1 (comap_ne_top_of_isPlaceOverPoint h) hγ hM (by rw [hr]; exact valuation_X_sub_eq_one_of_ne h hb hab)
    (by rw [hr, map_sub, AlgEquiv.commutes, hγ.1 b hb])

theorem ac_inf {O : ValuationSubring Ω} (h : AtI K O) {M : ℕ} (hM : 0 < M) {ζ : Ω} (hζ0 : ζ ≠ 0)
    {ν : Ω ≃ₐ[RatFunc K] Ω} (hν : Ine K O ν)
    (hs : ∀ s : Ω, s ^ M = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν s = ζ * s) {b : Ω} (hb : IsAlgebraic K b)
    {r : Ω} (hr : r ^ M = algebraMap (RatFunc K) Ω RatFunc.X - b) : ν r = ζ⁻¹ * r := by
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  obtain ⟨s, hs0⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ hM
  have ht0 : algebraMap (RatFunc K) Ω RatFunc.X ≠ 0 := by
    intro e; exact h.2 (by rw [e]; exact O.zero_mem)
  have hs00 : s ≠ 0 := by
    rintro rfl; rw [zero_pow hM.ne'] at hs0; exact inv_ne_zero ht0 hs0.symm
  have hw : (r * s) ^ M = 1 - b * (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ := by
    rw [mul_pow, hr, hs0, sub_mul, mul_inv_cancel₀ ht0]
  have hti : O.valuation (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ < 1 := by
    rw [FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ O (inv_ne_zero ht0), inv_inv]; exact h.2
  have hbO : O.valuation b ≤ 1 := (O.valuation_le_one_iff b).2 (ge_int_mem h.1 hb.isIntegral)
  have hu : O.valuation ((r * s) ^ M) = 1 := by
    rw [hw, sub_eq_add_neg, add_comm]
    refine valuation_add_eq_one_of_lt_one₂ ?_ (map_one _)
    rw [Valuation.map_neg, map_mul]
    calc O.valuation b * O.valuation (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹
        ≤ 1 * O.valuation (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ := mul_le_mul_left hbO _
      _ < 1 := by rw [one_mul]; exact hti
  have hfix : ν ((r * s) ^ M) = (r * s) ^ M := by
    rw [hw, map_sub, map_one, map_mul, hν.1 b hb, map_inv₀, AlgEquiv.commutes]
  have hfw := inertia_fixes_root_of_fixed_unit₂ h.1 (comap_ne_top_of_place_at_infinity h) hν hM hu hfix
  rw [map_mul, hs s hs0] at hfw
  have h2 : ν r * ζ = r := mul_right_cancel₀ hs00 (by rw [mul_assoc]; exact hfw)
  calc ν r = ζ⁻¹ * (ν r * ζ) := by rw [mul_comm (ν r) ζ, ← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
    _ = ζ⁻¹ * r := by rw [h2]

variable {ε : ℕ+ → Ω} (hε : ∀ M : ℕ+, IsPrimitiveRoot (ε M) (M : ℕ)) (hc : ∀ M N : ℕ+, ε (M * N) ^ (N : ℕ) = ε M)
include hε hc

theorem exists_canonical_inertia_generator_at_point (b : K) : ∃ (O : ValuationSubring Ω) (ν : Ω ≃ₐ[RatFunc K] Ω), IsPlaceOverPoint K O (algebraMap K Ω b) ∧
    Ine K O ν ∧ (∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν) ∧ ∀ (M : ℕ+) (r : Ω),
      r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω b → ν r = ε M * r := by
  obtain ⟨O, hO⟩ := exists_place_over_point₂ (Ω := Ω) b
  obtain ⟨a', ha', hne, -, hu⟩ := ge_at hO
  obtain ⟨ν, h1, h2, h3⟩ := exists_canonical_inertia_generator hO.2.1 hne hu hε hc
  exact ⟨O, ν, hO, h1, h2, fun M r hr => h3 M r (by rw [hr, algebraMap_xm_eq_X_sub, ha'])⟩

theorem exists_canonical_inertia_generator_at_infinity : ∃ (O : ValuationSubring Ω) (ν : Ω ≃ₐ[RatFunc K] Ω), AtI K O ∧
    Ine K O ν ∧ (∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν) ∧ ∀ (M : ℕ+) (s : Ω),
      s ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν s = ε M * s := by
  obtain ⟨O, hO⟩ := exists_place_over_infty (K := K) (Ω := Ω)
  obtain ⟨ν, h1, h2, h3⟩ := exists_canonical_inertia_generator hO.1 (comap_ne_top_of_place_at_infinity hO) (isUnif_placeAtInfty_inv_X hO) hε hc
  exact ⟨O, ν, hO, h1, h2, fun M s hs => h3 M s (by rw [hs, map_inv₀, ge_phi_X])⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
