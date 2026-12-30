import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ClosedSubgroup

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {Ω : Type} [Field Ω] [Algebra F Ω] [IsGalois F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  {O : ValuationSubring Ω} {V : Place k F} {t : F}

theorem algebraMap_const_mem_of_comap_eq (hO : O.comap (algebraMap F Ω) = V.1) (c : k) : algebraMap k Ω c ∈ O := by
  rw [IsScalarTower.algebraMap_apply k F Ω, ← ValuationSubring.mem_comap, hO]; exact V.2.1 c

theorem actsByConstant_one_of_valuation_eq_one (hO : O.comap (algebraMap F Ω) = V.1) (ht : IsUnif V t) {δ : Ω ≃ₐ[F] Ω} (hδ : stabilisesValuationRing O δ)
    {u : Ω} (hu : O.valuation u = 1) : actsByConstant O δ u (1 : k) := by
  obtain ⟨s, e, -, -, -, -, -, -, hres, -⟩ :=
    stabiliser_action_finite_level (k := k) hO ht (FiniteGaloisIntermediateField.adjoin F {u}).toIntermediateField
  obtain ⟨c, hc0, hc⟩ := hres u (FiniteGaloisIntermediateField.subset_adjoin F {u} rfl) hu
  exact acts_unit (algebraMap_const_mem_of_comap_eq hO) hδ hc0 hc

theorem actsByConstant_of_valuation_eq (hO : O.comap (algebraMap F Ω) = V.1) (ht : IsUnif V t) {δ : Ω ≃ₐ[F] Ω} (hδ : stabilisesValuationRing O δ)
    {a b : Ω} (hb : b ≠ 0) (hab : O.valuation a = O.valuation b) {c : k} (h : actsByConstant O δ b c) :
    actsByConstant O δ a c := by
  have hu : O.valuation (a / b) = 1 := by
    rw [map_div₀, hab, div_self ((Valuation.ne_zero_iff _).2 hb)]
  have h3 := actsByConstant_mul (algebraMap_const_mem_of_comap_eq hO) (actsByConstant_one_of_valuation_eq_one hO ht hδ hu) h
  rwa [one_mul, div_mul_cancel₀ _ hb] at h3

theorem apply_eq_of_fixes_uniformiser_roots (hO : O.comap (algebraMap F Ω) = V.1) (ht : IsUnif V t) {q : ℕ → Ω}
    (hq : ∀ n : ℕ, q n ^ n.factorial = algebraMap F Ω t) {δ : Ω ≃ₐ[F] Ω} (hδ : stabilisesValuationRing O δ)
    (h : ∀ n : ℕ, δ (q n) = q n) (z : Ω) : δ z = z := by
  obtain ⟨s, e, -, hs0, he, -, hv, -, -, -, hfix, -⟩ :=
    stabiliser_action_finite_level (k := k) hO ht (FiniteGaloisIntermediateField.adjoin F {z}).toIntermediateField
  obtain ⟨d, hd⟩ := Nat.dvd_factorial he le_rfl
  have ht0 : algebraMap F Ω t ≠ 0 := (map_ne_zero_iff _ (algebraMap F Ω).injective).2 ht.1
  have hw : (q e ^ d) ^ e = algebraMap F Ω t := by rw [← pow_mul, mul_comm, ← hd, hq]
  have hw0 : q e ^ d ≠ 0 := by
    intro h0
    rw [h0, zero_pow he.ne'] at hw
    exact ht0 hw.symm
  have hvv : O.valuation s = O.valuation (q e ^ d) := by
    have h1 : O.valuation s ^ e = O.valuation (q e ^ d) ^ e := by rw [← hv, ← map_pow, hw]
    exact (pow_left_inj₀ zero_le zero_le he.ne').1 h1
  have hA : actsByConstant O δ (q e ^ d) (1 : k) := by
    unfold actsByConstant
    rw [map_pow, h, div_self hw0]
    exact congruentToConstant_one
  exact hfix δ hδ (actsByConstant_of_valuation_eq hO ht hδ hw0 hvv hA) z (FiniteGaloisIntermediateField.subset_adjoin F {z} rfl)

theorem exists_algebraMap_eq_of_pow_eq_one₂ {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {x : Ω} {N : ℕ} (hN : 0 < N)
    (h : x ^ N = 1) : ∃ c : k, algebraMap k Ω c = x := by
  have hx : IsIntegral k x := IsIntegral.of_pow hN (by rw [h]; exact isIntegral_one)
  exact minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))

end
end AbsoluteGrothendieck.CurveSurfaceGroup
