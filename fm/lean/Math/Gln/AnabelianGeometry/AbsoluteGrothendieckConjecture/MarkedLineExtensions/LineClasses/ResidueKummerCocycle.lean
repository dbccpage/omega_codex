import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.TwoCuspCocycle

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section

section Pw
variable {R : Type} [Monoid R] {ζ : R} {M : ℕ+}

theorem pow_eq_pow_natCast_val (hz : ζ ^ (M : ℕ) = 1) (n : ℕ) : ζ ^ n = ζ ^ ((n : ZMod M).val) := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div n M, pow_add, pow_mul, hz, one_pow, mul_one]

theorem rootOfUnity_pow_val_add (hz : ζ ^ (M : ℕ) = 1) (u v : ZMod M) : ζ ^ (u + v).val = ζ ^ u.val * ζ ^ v.val := by
  rw [← pow_add, pow_eq_pow_natCast_val hz (u.val + v.val), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem rootOfUnity_pow_pow_val (hz : ζ ^ (M : ℕ) = 1) (a : ℕ) (u : ZMod M) :
    (ζ ^ a) ^ u.val = ζ ^ ((a : ZMod M) * u).val := by
  rw [← pow_mul, pow_eq_pow_natCast_val hz (a * u.val), Nat.cast_mul, ZMod.natCast_zmod_val]

theorem rootOfUnity_pow_val_coboundary (hz : ζ ^ (M : ℕ) = 1) (a : ℕ) (c u : ZMod M) :
    ζ ^ (((a : ZMod M) - 1) * c + u).val * ζ ^ c.val = ζ ^ u.val * (ζ ^ a) ^ c.val := by
  rw [rootOfUnity_pow_pow_val hz, ← rootOfUnity_pow_val_add hz, ← rootOfUnity_pow_val_add hz]
  congr 2
  ring
end Pw

variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω]

theorem lc_unit_root {M : ℕ+} {r : Ω} {c : K} (hr0 : r ≠ 0)
    (hr : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω c) (δ : Ω ≃ₐ[RatFunc K] Ω) :
    ∃ w : Ω, IsAlgebraic K w ∧ w ≠ 0 ∧ δ r = w * r := by
  have h1 : δ r ^ (M : ℕ) = r ^ (M : ℕ) := by
    rw [← map_pow, hr, IsScalarTower.algebraMap_apply K (RatFunc K) Ω, ← map_sub, AlgEquiv.commutes]
  refine ⟨δ r / r, IsAlgebraic.of_pow M.pos ?_, div_ne_zero ((map_ne_zero δ).2 hr0) hr0,
    (div_mul_cancel₀ _ hr0).symm⟩
  rw [div_pow, h1, div_self (pow_ne_zero _ hr0)]
  exact isAlgebraic_one

theorem lc_tau_fld {O O' : ValuationSubring Ω} (hO : ∀ c : K, algebraMap K Ω c ∈ O)
    (hO' : ∀ c : K, algebraMap K Ω c ∈ O') {M : ℕ+} {r ρ ρ' s : Ω} {c : K} {n : ℕ} (hr0 : r ≠ 0)
    (hr : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω c) (hρ : IsAlgebraic K ρ)
    (hρ' : IsAlgebraic K ρ') (hrρ : r - ρ ∈ O.nonunits) (hrρ' : r - ρ' ∈ O'.nonunits)
    {τ δ δ' : Ω ≃ₐ[RatFunc K] Ω} (hδO : ∀ z : Ω, z ∈ O ↔ δ z ∈ O)
    (hδτ : ∀ z : Ω, IsAlgebraic K z → δ z = τ z) (hδO' : ∀ z : Ω, z ∈ O' ↔ δ' z ∈ O')
    (hδτ' : ∀ z : Ω, IsAlgebraic K z → δ' z = τ z) (hK : (δ * δ'⁻¹) (r ^ n) = s * r ^ n) :
    τ ((ρ / ρ') ^ n) = s * (ρ / ρ') ^ n := by
  obtain ⟨w, hw, -, hδr⟩ := lc_unit_root hr0 hr δ
  obtain ⟨w', hw', hw0, hδr'⟩ := lc_unit_root hr0 hr δ'
  have hτ := lc_rho_act hO hδO hδτ hρ hw hrρ hδr
  have hτ' := lc_rho_act hO' hδO' hδτ' hρ' hw' hrρ' hδr'
  have e1 : (δ * δ'⁻¹) (δ' r) = δ r := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel_right]
  have e2 : (δ * δ'⁻¹) w' = w' := mul_inv_mem_geometricGroup hδτ hδτ' w' hw'
  rw [hδr', map_mul, e2, hδr] at e1
  have e3 : w' ^ n * s = w ^ n := by
    apply mul_right_cancel₀ (pow_ne_zero n hr0)
    rw [mul_assoc, ← hK, map_pow, ← mul_pow, e1, mul_pow]
  rw [map_pow, map_div₀, hτ, hτ', mul_div_mul_comm, mul_pow, div_pow w, ← e3,
    mul_div_cancel_left₀ _ (pow_ne_zero n hw0)]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Lc
