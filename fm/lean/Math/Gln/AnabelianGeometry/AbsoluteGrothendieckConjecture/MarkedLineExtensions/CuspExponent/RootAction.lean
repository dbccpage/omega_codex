import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.CuspCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Basic

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.Lc Polynomial
noncomputable section
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem X_sub_algebraic_ne_zero {c : Ω} (hc : IsAlgebraic K c) : algebraMap (RatFunc K) Ω RatFunc.X - c ≠ 0 := by
  intro h
  apply LineInertia.transcendental_lineCoordinate K Ω
  have e := sub_eq_zero.1 h
  unfold LineInertia.tt
  rw [e]
  exact hc

theorem root_X_sub_algebraic_ne_zero {M : ℕ+} {c : Ω} (hc : IsAlgebraic K c) {r : Ω}
    (hr : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - c) : r ≠ 0 := fun h0 =>
  X_sub_algebraic_ne_zero hc (by rw [← hr, h0, zero_pow M.ne_zero])

theorem exists_root_eq_pow_mul {M : ℕ+} {ζ : Ω} (hζ : IsPrimitiveRoot ζ (M : ℕ)) {γ : Ω ≃ₐ[RatFunc K] Ω}
    (hγ : ∀ z : Ω, IsAlgebraic K z → γ z = z) {c : Ω} (hc : IsAlgebraic K c) {r : Ω}
    (hr : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - c) : ∃ j : ℕ, γ r = ζ ^ j * r := by
  have h0 := root_X_sub_algebraic_ne_zero hc hr
  have hw : (γ r * r⁻¹) ^ (M : ℕ) = 1 := by
    rw [mul_pow, ← map_pow, hr, map_sub, AlgEquiv.commutes, hγ c hc, inv_pow, hr,
      mul_inv_cancel₀ (X_sub_algebraic_ne_zero hc)]
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hw
  refine ⟨j, ?_⟩
  rw [hj, mul_assoc, inv_mul_cancel₀ h0, mul_one]

theorem root_X_sub_eq_inv_mul_at_infinity {O : ValuationSubring Ω} (hO : AtI K O) {M : ℕ+} {ζ : Ω} (hζ : IsPrimitiveRoot ζ (M : ℕ))
    {ν : Ω ≃ₐ[RatFunc K] Ω} (hν : Ine K O ν)
    (hs : ∀ s : Ω, s ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν s = ζ * s)
    {c : Ω} (hc : IsAlgebraic K c) {r : Ω} (hr : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - c) :
    ν r = ζ⁻¹ * r := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc K)
  set X := algebraMap (RatFunc K) Ω RatFunc.X with hXd
  have hX0 : X ≠ 0 := by
    have := X_sub_algebraic_ne_zero (K := K) (Ω := Ω) (c := 0) isAlgebraic_zero
    rwa [sub_zero] at this
  obtain ⟨s, hs0⟩ := IsAlgClosed.exists_pow_nat_eq (X⁻¹) M.pos
  obtain ⟨j, hj⟩ := exists_root_eq_pow_mul hζ hν.1 hc hr
  have hcO : c ∈ O := lc_alg_mem hO.1 hc
  have hXi : O.valuation X⁻¹ < 1 := by
    have h1 : 1 < O.valuation X := not_le.1 (mt (O.valuation_le_one_iff X).1 hO.2)
    rw [map_inv₀, inv_lt_one₀ (lt_trans zero_lt_one h1)]
    exact h1
  have hn : (r * s) ^ (M : ℕ) - 1 ∈ O.nonunits := by
    rw [mul_pow, hr, hs0, sub_mul, mul_inv_cancel₀ hX0, sub_sub_cancel_left, ValuationSubring.mem_nonunits_iff,
      Valuation.map_neg, map_mul]
    calc O.valuation c * O.valuation X⁻¹ ≤ 1 * O.valuation X⁻¹ :=
          mul_le_mul_left ((O.valuation_le_one_iff _).2 hcO) _
      _ < 1 := by rwa [one_mul]
  have he := congrArg (Polynomial.eval (r * s)) (X_pow_sub_C_eq_prod hζ M.pos (one_pow (M : ℕ)))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at he
  rw [he, ValuationSubring.mem_nonunits_iff, map_prod] at hn
  obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.range (M : ℕ), O.valuation (r * s - ζ ^ a * 1) < 1 := by
    by_contra hc'
    push Not at hc'
    exact absurd hn (not_lt.2 (Finset.one_le_prod' hc'))
  have hz : IsAlgebraic K ζ := IsAlgebraic.of_pow M.pos (by rw [hζ.pow_eq_one]; exact isAlgebraic_one)
  have hρ : IsAlgebraic K (ζ ^ a * 1) := (hz.pow a).mul isAlgebraic_one
  have hact : ν (r * s) = (ζ ^ j * ζ) * (r * s) := by
    rw [map_mul, hj, hs s hs0]; ring
  have h1 := lc_rho_act (τ := 1) hO.1 hν.2 (fun z hz => by rw [hν.1 z hz]; rfl) hρ ((hz.pow j).mul hz)
    ((O.mem_nonunits_iff).2 ha) hact
  rw [AlgEquiv.one_apply] at h1
  have hρ0 : ζ ^ a * 1 ≠ 0 := by rw [mul_one]; exact pow_ne_zero _ (hζ.ne_zero M.ne_zero)
  have h2 : ζ ^ j * ζ = 1 := by
    have := mul_right_cancel₀ hρ0 (h1.symm.trans (one_mul _).symm)
    exact this
  rw [hj, eq_inv_of_mul_eq_one_left h2]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
