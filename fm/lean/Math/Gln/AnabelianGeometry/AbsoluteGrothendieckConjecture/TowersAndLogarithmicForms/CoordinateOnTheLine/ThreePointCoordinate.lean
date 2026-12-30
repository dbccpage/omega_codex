import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.GenusZeroGenerator

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem valuation_algebraMap_mul_lt_one_iff {c : k} (hc : c ≠ 0) (V : Place k F) (x : F) :
    V.1.valuation (algebraMap k F c * x) < 1 ↔ V.1.valuation x < 1 := by
  rw [val_lt_one_iff, val_lt_one_iff]
  by_cases hx : x = 0
  · simp [hx]
  have hc' : algebraMap k F c ≠ 0 := (map_ne_zero _).2 hc
  rw [ord_mul V hc' hx, ord_const, zero_add]
  simp [hx, hc']

theorem exists_unique_simple_zero_sub_const {τ : F} (hτ : k⟮τ⟯ = ⊤) (a : k) :
    ∃ Z : Place k F, ∀ V : Place k F, V.1.valuation (τ - algebraMap k F a) < 1 → V = Z ∧ IsUnif V (τ - algebraMap k F a) := by
  have hne : τ - algebraMap k F a ≠ 0 := by
    intro h
    apply transcendental_of_adjoin_simple_eq_top hτ
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have hg : k⟮(τ - algebraMap k F a)⁻¹⟯ = ⊤ := by
    rw [← hτ]
    apply adjoin_simple_eq_of_mem_of_mem
    · exact inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self k τ) (IntermediateField.algebraMap_mem _ a))
    · have h := add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self k (τ - algebraMap k F a)⁻¹))
        (IntermediateField.algebraMap_mem k⟮(τ - algebraMap k F a)⁻¹⟯ a)
      rwa [inv_inv, sub_add_cancel] at h
  obtain ⟨Z, hZ, hZ'⟩ := exists_unique_simple_pole_of_adjoin_eq_top hg
  refine ⟨Z, fun V hV => ?_⟩
  rw [val_lt_one_iff] at hV
  have h1 := hV.resolve_left hne
  have h2 : ord V (τ - algebraMap k F a)⁻¹ = -ord V (τ - algebraMap k F a) := ord_inv V _
  have hVZ : V = Z := by
    by_contra h
    have := hZ' V h
    omega
  subst hVZ
  refine ⟨rfl, isUnif_of_ord V ?_⟩
  omega

theorem exists_generator_pole_zero_one_at_three_places (hg : gen k F = 0) (P0 P1 P2 : Place k F) (h01 : P0 ≠ P1) (h02 : P0 ≠ P2) (h12 : P1 ≠ P2) :
    ∃ τ : F, k⟮τ⟯ = ⊤ ∧ IsUnif P0 τ⁻¹ ∧ (∀ V, V ≠ P0 → τ ∈ V.1) ∧ P1.1.valuation τ < 1 ∧
      P2.1.valuation (τ - 1) < 1 := by
  obtain ⟨τ0, h0top, h0P, h0V⟩ := exists_generator_simple_pole_of_genus_zero hg P0
  obtain ⟨a1, ha1⟩ := exists_value_thm P1 ((mem_iff_ord P1 τ0).2 (h0V P1 h01.symm))
  have hm2 : τ0 - algebraMap k F a1 ∈ P2.1 :=
    sub_mem ((mem_iff_ord P2 τ0).2 (h0V P2 h02.symm)) (P2.2.1 a1)
  obtain ⟨a2, ha2⟩ := exists_value_thm P2 hm2
  have h1top : k⟮τ0 - algebraMap k F a1⟯ = ⊤ := by
    rw [← h0top]
    apply adjoin_simple_eq_of_mem_of_mem
    · exact sub_mem (IntermediateField.mem_adjoin_simple_self k τ0) (IntermediateField.algebraMap_mem _ a1)
    · have h := add_mem (IntermediateField.mem_adjoin_simple_self k (τ0 - algebraMap k F a1))
        (IntermediateField.algebraMap_mem k⟮τ0 - algebraMap k F a1⟯ a1)
      rwa [sub_add_cancel] at h
  have ha20 : a2 ≠ 0 := by
    rintro rfl
    obtain ⟨Z, hZ⟩ := exists_unique_simple_zero_sub_const h1top 0
    have e1 := (hZ P1 (by rw [map_zero, sub_zero]; exact ha1)).1
    have e2 := (hZ P2 ha2).1
    exact h12 (e1.trans e2.symm)
  set τ1 := τ0 - algebraMap k F a1 with hτ1
  set τ := algebraMap k F a2⁻¹ * τ1 with hτ
  have hτ0 : τ0 = algebraMap k F a2 * τ + algebraMap k F a1 := by
    rw [hτ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha20, map_one, one_mul, hτ1, sub_add_cancel]
  have htop : k⟮τ⟯ = ⊤ := by
    rw [← h1top]
    apply adjoin_simple_eq_of_mem_of_mem
    · exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self k τ1)
    · have : τ1 = algebraMap k F a2 * τ := by
        rw [hτ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha20, map_one, one_mul]
      rw [this]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self k τ)
  obtain ⟨Z, hZ, hZ'⟩ := exists_unique_simple_pole_of_adjoin_eq_top htop
  have hZP : Z = P0 := by
    by_contra h
    have h3 : τ ∈ P0.1 := (mem_iff_ord P0 τ).2 (hZ' P0 (Ne.symm h))
    have h4 : τ0 ∈ P0.1 := by
      rw [hτ0]; exact add_mem (mul_mem (P0.2.1 a2) h3) (P0.2.1 a1)
    have := (mem_iff_ord P0 τ0).1 h4
    omega
  subst hZP
  refine ⟨τ, htop, isUnif_of_ord Z (by rw [ord_inv, hZ]; norm_num), fun V hV => (mem_iff_ord V τ).2 (hZ' V hV),
    (valuation_algebraMap_mul_lt_one_iff (inv_ne_zero ha20) P1 τ1).2 ha1, ?_⟩
  have : τ - 1 = algebraMap k F a2⁻¹ * (τ1 - algebraMap k F a2) := by
    have e : algebraMap k F a2⁻¹ * algebraMap k F a2 = 1 := by rw [← map_mul, inv_mul_cancel₀ ha20, map_one]
    rw [mul_sub, e, hτ]
  rw [this]
  exact (valuation_algebraMap_mul_lt_one_iff (inv_ne_zero ha20) P2 _).2 ha2

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
