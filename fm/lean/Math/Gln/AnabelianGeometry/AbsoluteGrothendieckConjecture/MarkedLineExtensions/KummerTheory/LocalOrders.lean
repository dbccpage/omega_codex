import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.RootsOfUnitsInertia

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.Lc AbsoluteGrothendieck.LocalLinesDensityOne.Un
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] in
theorem ev_X_sub_C (a : AA K Ω) : ev K Ω (X - C a) = tt K Ω - algebraMap (AA K Ω) Ω a := by
  simp [ev]

omit [CharZero K] in
theorem ev_mem_valuationSubring {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O) {a : AA K Ω}
    (hn : tt K Ω - algebraMap (AA K Ω) Ω a ∈ O.nonunits) (s : (AA K Ω)[X]) : ev K Ω s ∈ O := by
  have ht : tt K Ω ∈ O := by
    have h1 : tt K Ω - algebraMap (AA K Ω) Ω a ∈ O :=
      (O.valuation_le_one_iff _).1 (le_of_lt ((O.mem_nonunits_iff).1 hn))
    simpa using add_mem h1 (ge_A_mem hK a)
  rw [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem (ge_A_mem hK _) (pow_mem ht i)

omit [CharZero K] in
theorem valuation_ev_eq_one_of_eval_ne_zero {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O) {a : AA K Ω}
    (hn : tt K Ω - algebraMap (AA K Ω) Ω a ∈ O.nonunits) {p : (AA K Ω)[X]} (hp : p.eval a ≠ 0) :
    O.valuation (ev K Ω p) = 1 := by
  set s := (p - C (p.eval a)) /ₘ (X - C a)
  have hs : (X - C a) * s = p - C (p.eval a) :=
    mul_divByMonic_eq_iff_isRoot.2 (by simp [IsRoot])
  have he : ev K Ω p = algebraMap (AA K Ω) Ω (p.eval a) + ev K Ω s * (tt K Ω - algebraMap (AA K Ω) Ω a) := by
    rw [← ev_X_sub_C, ← map_mul, mul_comm, hs, map_sub]
    simp [ev]
  rw [he]
  refine valuation_unit_add_eq_one (valuation_algebraic_eq_one hK (mem_algebraicClosure_iff.1 (p.eval a).2)
    ((_root_.map_ne_zero _).2 hp)) ?_
  rw [map_mul]
  calc O.valuation (ev K Ω s) * O.valuation (tt K Ω - algebraMap (AA K Ω) Ω a)
      ≤ 1 * O.valuation (tt K Ω - algebraMap (AA K Ω) Ω a) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (ev_mem_valuationSubring hK hn s)) _
    _ < 1 := by rw [one_mul]; exact (O.mem_nonunits_iff).1 hn

theorem pow_eq_pow_of_inertia_fixed {O : ValuationSubring Ω} {a : AA K Ω} (hO : IsPlaceOverPoint K O (algebraMap (AA K Ω) Ω a))
    {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : Ine K O γ) {M : ℕ+} {ζ : Ω} {r : Ω}
    (hr : r ^ (M : ℕ) = tt K Ω - algebraMap (AA K Ω) Ω a) (hγr : γ r = ζ * r) {b : Ω} (hb : b ≠ 0)
    (hγb : γ b = b) {m m' : ℕ} {p q : (AA K Ω)[X]} (hp : p.eval a ≠ 0) (hq : q.eval a ≠ 0)
    (h : b ^ (M : ℕ) * ev K Ω ((X - C a) ^ m' * q) = ev K Ω ((X - C a) ^ m * p)) : ζ ^ m = ζ ^ m' := by
  obtain ⟨-, -, hne, -⟩ := ge_at hO
  have hK := hO.2.1
  have hn := hO.2.2
  have hvp := valuation_ev_eq_one_of_eval_ne_zero hK hn hp
  have hvq := valuation_ev_eq_one_of_eval_ne_zero hK hn hq
  have hq0 : ev K Ω q ≠ 0 := by intro h0; rw [h0, map_zero] at hvq; exact zero_ne_one hvq
  have : IsAlgClosed Ω := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (ev K Ω p / ev K Ω q) M.pos
  have hvw : O.valuation w = 1 := valuation_root_eq_one M.ne_zero (by rw [hw, map_div₀, hvp, hvq, div_one])
  have hw0 : w ≠ 0 := by intro h0; rw [h0, map_zero] at hvw; exact zero_ne_one hvw
  have hγw : γ w = w := inertia_fixes_unit_of_fixes_pow hK hne hγ M.pos hvw (by
    rw [hw, ← ge_phi_poly K Ω p, ← ge_phi_poly K Ω q, ← map_div₀, ge_geo_phi hγ.1])
  have hr0 : r ≠ 0 := root_X_sub_algebraic_ne_zero hO.1 hr
  rw [map_mul, map_mul, map_pow, map_pow, ev_X_sub_C, ← hr] at h
  have hpow : (r ^ m * w) ^ (M : ℕ) = (b * r ^ m') ^ (M : ℕ) := by
    rw [mul_pow, mul_pow, hw, ← pow_mul, ← pow_mul, mul_comm m, mul_comm m', pow_mul, pow_mul]
    rw [← mul_div_assoc, div_eq_iff hq0]
    linear_combination h.symm
  obtain ⟨ξ, -, hξ⟩ := exists_rootOfUnity_mul_of_pow_eq (k := AA K Ω) M.pos (mul_ne_zero hb (pow_ne_zero _ hr0)) hpow
  have hγξ : γ (algebraMap (AA K Ω) Ω ξ) = algebraMap (AA K Ω) Ω ξ := hγ.1 _ (mem_algebraicClosure_iff.1 ξ.2)
  have h1 : γ (r ^ m * w) = ζ ^ m * (r ^ m * w) := by rw [map_mul, map_pow, hγr, hγw]; ring
  have h2 : γ (r ^ m * w) = ζ ^ m' * (r ^ m * w) := by
    rw [hξ, map_mul, map_mul, map_pow, hγξ, hγb, hγr]; ring
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hr0) hw0) (h1.symm.trans h2)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
