import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.RationalFunctionGaloisGroup

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] {O : ValuationSubring Ω}

omit [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem lc_alg_mem (hO : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω} (hz : IsAlgebraic K z) : z ∈ O := by
  let : Algebra K O := ((algebraMap K Ω).codRestrict O.toSubring hO).toAlgebra
  have : IsScalarTower K O Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Ω)).1 hz.isIntegral.tower_top
  rw [← hw]
  exact w.2

omit [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem lc_alg_unit (hO : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω} (hz : IsAlgebraic K z) (h0 : z ≠ 0) :
    z ∉ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  push Not
  exact ⟨h0, lc_alg_mem hO (IsAlgebraic.inv_iff.2 hz)⟩

theorem lc_alg_map (δ : Ω ≃ₐ[RatFunc K] Ω) {z : Ω} (hz : IsAlgebraic K z) : IsAlgebraic K (δ z) :=
  IsAlgebraic.algHom (δ.restrictScalars K).toAlgHom hz

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem lc_nonunit_map (δ : Ω ≃ₐ[RatFunc K] Ω) (hδ : ∀ z : Ω, z ∈ O ↔ δ z ∈ O) (z : Ω) :
    z ∈ O.nonunits ↔ δ z ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, ← hδ,
    map_eq_zero_iff δ δ.injective]

omit [IsScalarTower K (RatFunc K) Ω] in
theorem lc_rho [IsAlgClosure (RatFunc K) Ω] {b c : K} (hA : IsPlaceOverPoint K O (algebraMap K Ω b)) {M : ℕ+} {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (M : ℕ)) {r : Ω}
    (hr : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω c) :
    ∃ ρ : Ω, IsAlgebraic K ρ ∧ ρ ^ (M : ℕ) = algebraMap K Ω (b - c) ∧ r - ρ ∈ O.nonunits := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc K)
  obtain ⟨ρ0, h0⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (b - c)) M.pos
  have he := congrArg (Polynomial.eval r) (X_pow_sub_C_eq_prod hζ M.pos h0)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at he
  have hn : r ^ (M : ℕ) - algebraMap K Ω (b - c) ∈ O.nonunits := by
    rw [hr, map_sub]
    convert hA.2.2 using 1
    ring
  rw [he, ValuationSubring.mem_nonunits_iff, map_prod] at hn
  obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.range (M : ℕ), O.valuation (r - ζ ^ a * ρ0) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd hn (not_lt.2 (Finset.one_le_prod' hc))
  have hz : IsAlgebraic K ζ := IsAlgebraic.of_pow M.pos (by rw [hζ.pow_eq_one]; exact isAlgebraic_one)
  have hρ0 : IsAlgebraic K ρ0 := IsAlgebraic.of_pow M.pos (by rw [h0]; exact isAlgebraic_algebraMap _)
  refine ⟨ζ ^ a * ρ0, (hz.pow a).mul hρ0, ?_, (O.mem_nonunits_iff).2 ha⟩
  rw [mul_pow, ← pow_mul, mul_comm a, pow_mul, hζ.pow_eq_one, one_pow, one_mul, h0]

theorem lc_rho_act (hO : ∀ c : K, algebraMap K Ω c ∈ O) {δ τ : Ω ≃ₐ[RatFunc K] Ω}
    (hδO : ∀ z : Ω, z ∈ O ↔ δ z ∈ O) (hδτ : ∀ z : Ω, IsAlgebraic K z → δ z = τ z) {r ρ w : Ω}
    (hρ : IsAlgebraic K ρ) (hw : IsAlgebraic K w) (hrρ : r - ρ ∈ O.nonunits) (hδr : δ r = w * r) :
    τ ρ = w * ρ := by
  have h1 : δ (r - ρ) ∈ O.nonunits := (lc_nonunit_map δ hδO _).1 hrρ
  rw [map_sub, hδr, hδτ ρ hρ] at h1
  have h2 : w * (r - ρ) ∈ O.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff] at hrρ ⊢
    rw [map_mul]
    calc O.valuation w * O.valuation (r - ρ) ≤ 1 * O.valuation (r - ρ) :=
          mul_le_mul_left ((O.valuation_le_one_iff _).2 (lc_alg_mem hO hw)) _
      _ < 1 := by rwa [one_mul]
  have h3 : w * ρ - τ ρ ∈ O.nonunits := by
    have := sub_mem h1 h2
    convert this using 1
    ring
  by_contra hne
  exact lc_alg_unit hO ((hw.mul hρ).sub (by rw [← hδτ ρ hρ]; exact lc_alg_map δ hρ))
    (sub_ne_zero.2 (Ne.symm hne)) h3

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Lc
