import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.RootCongruence

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] {Ω : Type} [Field Ω] [Algebra M Ω]
  {D : Finset (Qb p)} {S : Finset (Place (Qb p) M)}

theorem valuation_algEquiv_lt_one_of_stabilises (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω) (hδ : ∀ z, z ∈ O ↔ δ z ∈ O) {y : Ω}
    (hy : O.valuation y < 1) : O.valuation (δ y) < 1 := by
  by_cases h0 : y = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  have h1 : δ y ≠ 0 := by simpa using h0
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ O h0] at hy
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ O h1, ← map_inv₀]
  exact fun h => hy ((hδ _).2 h)

theorem valuation_const_eq_one_of_comap_eq (V : Place (Qb p) M) (O : ValuationSubring Ω) (hO : O.comap (algebraMap M Ω) = V.1)
    {c : Qb p} (hc : c ≠ 0) : O.valuation (algebraMap M Ω (algebraMap (Qb p) M c)) = 1 := by
  have hm : ∀ d : Qb p, algebraMap M Ω (algebraMap (Qb p) M d) ∈ O := fun d => by
    have : algebraMap (Qb p) M d ∈ O.comap (algebraMap M Ω) := by rw [hO]; exact V.2.1 d
    exact this
  have h1 := (O.valuation_le_one_iff _).2 (hm c)
  have h2 := (O.valuation_le_one_iff _).2 (hm c⁻¹)
  rw [map_inv₀, map_inv₀, map_inv₀] at h2
  have hpos : 0 < O.valuation (algebraMap M Ω (algebraMap (Qb p) M c)) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff]; simpa using hc
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem inertia_fixes_root_linearParameter (hL : CurveSurfaceGroup.IsBranchLocusOverLine D S) (V : Place (Qb p) M) (hV : V ∉ S) (a : Qb p) (ha : a ∈ D) (n : ℕ)
    (hn : 0 < n) (ζ : Qb p) (hζ : IsPrimitiveRoot ζ n) (r : Ω) (hr : r ^ n = algebraMap M Ω (linearParameter M a))
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap M Ω) = V.1) (δ : Ω ≃ₐ[M] Ω)
    (hδ : ∀ z, z ∈ O ↔ δ z ∈ O) : δ r = r := by
  haveI : NeZero n := ⟨hn.ne'⟩
  set g : Qb p →+* Ω := (algebraMap M Ω).comp (algebraMap (Qb p) M) with hg
  obtain ⟨b, hb0, hbv⟩ := exists_ne_zero_valuation_root_sub_const_lt_one hL V hV a ha n hn ζ hζ r hr O hO
  have hgb : O.valuation (g b) = 1 := valuation_const_eq_one_of_comap_eq V O hO hb0
  have hr1 : O.valuation r = 1 := by
    have := Valuation.map_eq_of_sub_lt O.valuation (x := g b) (y := r) (by rw [hgb]; exact hbv)
    rw [this, hgb]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr1
    exact zero_ne_one hr1
  have hu : (δ r / r) ^ n = 1 := by
    rw [div_pow, ← map_pow, hr, AlgEquiv.commutes, ← hr, div_self (pow_ne_zero _ hr0)]
  obtain ⟨j, -, hj⟩ := (hζ.map_of_injective g.injective).eq_pow_of_pow_eq_one hu
  by_contra hne
  have hj1 : ζ ^ j - 1 ≠ 0 := by
    intro h
    apply hne
    have : δ r / r = 1 := by rw [← hj, ← map_pow, sub_eq_zero.1 h, map_one]
    rwa [div_eq_one_iff_eq hr0] at this
  have e1 : δ r - r = g (ζ ^ j - 1) * r := by
    rw [map_sub, map_pow, map_one, hj, sub_mul, div_mul_cancel₀ _ hr0, one_mul]
  have hlt1 : O.valuation (δ r - g b) < 1 := by
    have := valuation_algEquiv_lt_one_of_stabilises O δ hδ hbv
    rwa [map_sub, AlgEquiv.commutes] at this
  have hlt : O.valuation (δ r - r) < 1 := by
    have e2 : δ r - r = (δ r - g b) - (r - g b) := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt1 hbv)
  rw [e1, map_mul, hr1, mul_one] at hlt
  have hc1 : O.valuation (g (ζ ^ j - 1)) = 1 := valuation_const_eq_one_of_comap_eq V O hO hj1
  rw [hc1] at hlt
  exact lt_irrefl _ hlt

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
