import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {K k F : Type} [Field K] [Field k] [Field F] {O : ValuationSubring K} {π : K → k} (κ : K →+* F)
theorem valuation_const_lt_one_iff {R : ValuationSubring F} (hR : ∀ a, κ a ∈ R ↔ a ∈ O) (a : K) : R.valuation (κ a) < 1 ↔ O.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, hR, map_eq_zero]
theorem inv_mem_of_valuation_eq_one {R : ValuationSubring F} {x : F} (hx : R.valuation x = 1) : x⁻¹ ∈ R :=
  (R.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
theorem valuationSubring_eq_of_le_of_comap_eq {R S : ValuationSubring F} (hR : ∀ a, κ a ∈ R ↔ a ∈ O) (hS : ∀ a, κ a ∈ S ↔ a ∈ O)
    (hv : ∀ f : F, f ≠ 0 → ∃ a, R.valuation (κ a * f) = 1) (hle : R ≤ S) : R = S := by
  refine le_antisymm hle fun f hf => ?_
  by_cases f0 : f = 0
  · rw [f0]; exact R.zero_mem
  obtain ⟨a, ha⟩ := hv f f0
  have a0 : κ a ≠ 0 := fun e => by rw [e, zero_mul, map_zero] at ha; exact zero_ne_one ha
  have h1 : κ a⁻¹ ∈ S := by
    have := S.mul_mem _ _ hf (hle (inv_mem_of_valuation_eq_one ha))
    rwa [show f * (κ a * f)⁻¹ = κ a⁻¹ by rw [map_inv₀]; field_simp] at this
  have := R.mul_mem _ _ ((hR _).2 ((hS _).1 h1)) ((R.valuation_le_one_iff _).1 ha.le)
  rwa [map_inv₀, inv_mul_cancel_left₀ a0] at this
theorem exists_common_denominator_valuationSubrings [Infinite k] (h : IsResidueMap₂ O π) {V : Type} [Finite V] (R : V → ValuationSubring F) (hR : ∀ v a, κ a ∈ R v ↔ a ∈ O) (f : F) :
    ∃ s, ∀ w, s ∈ R w ∧ s * f ∈ R w ∧ (f ∈ R w → (R w).valuation s = 1) ∧ (f ∉ R w → (R w).valuation s < 1) := by
  have hb : ∀ w, {y : k | ∃ e ∈ O, π e = y ∧ (R w).valuation (1 + κ e * f) < 1}.Finite := fun w => by
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨e, he, rfl, h1⟩ _ ⟨e', he', rfl, h2⟩
    have h3 : (R w).valuation (κ (e - e')) < 1 := by
      rw [show κ (e - e') = κ e * (1 + κ e' * f) - κ e' * (1 + κ e * f) by rw [map_sub]; ring]
      refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_mul]
      · exact mul_lt_one_of_nonneg_of_lt_one_right (((R w).valuation_le_one_iff _).2 ((hR w _).2 he)) zero_le h2
      · exact mul_lt_one_of_nonneg_of_lt_one_right (((R w).valuation_le_one_iff _).2 ((hR w _).2 he')) zero_le h1
    have h4 := (h.ker _ (sub_mem he he')).2 ((valuation_const_lt_one_iff κ (hR w) _).1 h3)
    rwa [h.sub he he', sub_eq_zero] at h4
  obtain ⟨y, hy⟩ := ((Set.finite_iUnion hb).insert 0).exists_notMem
  obtain ⟨e, he, rfl⟩ := h.sur y
  simp only [Set.mem_insert_iff, Set.mem_iUnion, not_or, not_exists] at hy
  have e1 : e⁻¹ ∈ O := (h.inv he hy.1).1
  have e0 : κ e ≠ 0 := (map_ne_zero κ).2 fun e0 => hy.1 (by rw [e0, h.zero])
  refine ⟨(1 + κ e * f)⁻¹, fun w => ?_⟩
  have g : 1 ≤ (R w).valuation (1 + κ e * f) := not_lt.1 fun H => hy.2 w ⟨e, he, rfl, H⟩
  have g0 : 1 + κ e * f ≠ 0 := fun H => by rw [H, map_zero] at g; exact not_lt.2 g zero_lt_one
  have g1 : (R w).valuation (1 + κ e * f)⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ g
  have g2 := ((R w).valuation_le_one_iff _).1 g1
  have g3 : (1 + κ e * f)⁻¹ * f ∈ R w := by
    have := (R w).mul_mem _ _ ((hR w _).2 e1) (sub_mem (R w).one_mem g2)
    rwa [show κ e⁻¹ * (1 - (1 + κ e * f)⁻¹) = (1 + κ e * f)⁻¹ * f by rw [map_inv₀]; field_simp; ring] at this
  refine ⟨g2, g3, fun hf => ?_, fun hf => lt_of_le_of_ne g1 fun H => hf ?_⟩
  · rw [map_inv₀, le_antisymm (((R w).valuation_le_one_iff _).2 (add_mem (R w).one_mem (mul_mem ((hR w _).2 he) hf))) g, inv_one]
  · have := (R w).mul_mem _ _ (inv_mem_of_valuation_eq_one H) g3
    rwa [inv_mul_cancel_left₀ (inv_ne_zero g0)] at this
theorem exists_separating_unit_valuationSubrings [Infinite k] (h : IsResidueMap₂ O π) {V : Type} [Finite V] (R : V → ValuationSubring F) (hi : R.Injective) (hR : ∀ v a, κ a ∈ R v ↔ a ∈ O)
    (hv : ∀ v (f : F), f ≠ 0 → ∃ a, (R v).valuation (κ a * f) = 1) (v : V) :
    ∃ u, (R v).valuation u = 1 ∧ ∀ w, w ≠ v → (R w).valuation u < 1 := by
  have := Fintype.ofFinite V
  have k1 : ∀ w, ∃ s, (R v).valuation s = 1 ∧ (∀ z, (R z).valuation s ≤ 1) ∧ (w ≠ v → (R w).valuation s < 1) := fun w => by
    by_cases e : w = v
    · exact ⟨1, map_one _, fun _ => (map_one _).le, fun H => (H e).elim⟩
    have : ¬ R v ≤ R w := fun H => e (hi (valuationSubring_eq_of_le_of_comap_eq κ (hR v) (hR w) (hv v) H)).symm
    obtain ⟨f, f1, f2⟩ := SetLike.not_le_iff_exists.1 this
    obtain ⟨s, hs⟩ := exists_common_denominator_valuationSubrings κ h R hR f
    exact ⟨s, (hs v).2.2.1 f1, fun z => ((R z).valuation_le_one_iff _).2 (hs z).1, fun _ => (hs w).2.2.2 f2⟩
  choose s hs using k1
  refine ⟨∏ w, s w, by rw [map_prod]; exact Finset.prod_eq_one fun w _ => (hs w).1, fun w hw => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w), map_mul, map_prod]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ((hs w).2.2 hw) (Finset.prod_le_one' fun z _ => (hs z).2.1 w)
end
theorem gb2_holds : GaussValuationApproximation := by
  intro K _ _ _ k _ _ _ O π h M V _ R hi hR g hg
  have := Fintype.ofFinite V
  choose u u1 u2 using exists_separating_unit_valuationSubrings M.κ h R hi (fun v => (hR v).1) fun v => (hR v).2
  choose s hs using fun v => exists_common_denominator_valuationSubrings M.κ h R (fun v => (hR v).1) (g v)
  have sm : ∀ v w x, w ≠ v → x ∈ R w → (R w).valuation (u v * x) < 1 := fun v w x e hx => by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (u2 v w e) (((R w).valuation_le_one_iff _).2 hx)
  refine ⟨(∑ v, u v * (s v * g v)) / ∑ v, u v * s v, fun w => ?_⟩
  have hT : (R w).valuation (∑ v, u v * s v) = 1 := by
    have t1 : (R w).valuation (u w * s w) = 1 := by rw [map_mul, u1, (hs w w).2.2.1 (hg w), mul_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), Valuation.map_add_eq_of_lt_left, t1]
    rw [t1]
    exact Valuation.map_sum_lt _ one_ne_zero fun v hv => sm v w _ (Finset.ne_of_mem_erase hv).symm (hs v w).1
  have T0 : ∑ v, u v * s v ≠ 0 := fun e => by rw [e, map_zero] at hT; exact zero_ne_one hT
  have key : (R w).valuation ((∑ v, u v * (s v * g v)) / (∑ v, u v * s v) - g w) < 1 := by
    rw [div_sub' T0, map_div₀, hT, div_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun v _ => ?_
    by_cases e : w = v
    · subst e
      rw [mul_assoc, sub_self, map_zero]; exact zero_lt_one
    · rw [mul_assoc, ← mul_sub]
      exact sm v w _ e (sub_mem (hs v w).2.1 (mul_mem (hs v w).1 (hg w)))
  refine ⟨?_, key⟩
  have := add_mem (((R w).valuation_le_one_iff _).1 key.le) (hg w)
  rwa [sub_add_cancel] at this
end ProPGrothendieck.NodalCurveReduction
