import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem exists_single_pole_order_le_genus_add_one (P : Place k F) : ∃ t : F, ord P t < 0 ∧ -((gen k F : ℤ) + 1) ≤ ord P t ∧ ∀ V, V ≠ P → 0 ≤ ord V t := by
  by_contra hn
  have h := riemann_roch₂ (Finsupp.single P ((gen k F : ℤ) + 1))
  rw [deg_single] at h
  have hs : RiemannRochSubspace₄ (Finsupp.single P ((gen k F : ℤ) + 1)) ≤ RiemannRochSubspace₄ (0 : Dv k F) := by
    intro t ht
    rw [mem_riemannRochSpace_iff₆] at ht ⊢
    refine ht.imp id fun ht V => ?_
    have h0 : ∀ V, V ≠ P → 0 ≤ ord V t := fun V hV => by
      have := ht V
      rwa [Finsupp.single_eq_of_ne hV, neg_zero] at this
    by_cases hV : V = P
    · subst hV
      by_contra hl
      refine hn ⟨t, by simpa using hl, ?_, h0⟩
      have := ht V
      rwa [Finsupp.single_eq_same] at this
    · simpa using h0 V hV
  have := riemannRochSpace_finiteDimensional (0 : Dv k F)
  have h1 := Submodule.finrank_mono hs
  rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, dim_riemannRoch_zero] at h1
  omega

omit [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
theorem card_support_le_deg_of_nonneg₂ (E : Dv k F) (h : ∀ V, 0 ≤ E V) : (E.support.card : ℤ) ≤ deg E := by
  unfold deg Finsupp.sum
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun V hV => ?_
  have := h V
  have := Finsupp.mem_support_iff.1 hV
  simp only [Nat.cast_one]
  omega

theorem eq_of_valuation_sub_algebraMap_lt_one₅ (V : Place k F) (t : F) (a b : k) (ha : V.1.valuation (t - algebraMap k F a) < 1)
    (hb : V.1.valuation (t - algebraMap k F b) < 1) : a = b := by
  have h : V.1.valuation (algebraMap k F (a - b)) < 1 := by
    have e : algebraMap k F (a - b) = (t - algebraMap k F b) - (t - algebraMap k F a) := by rw [map_sub]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hb ha
  rw [val_lt_one_iff, ord_const] at h
  rcases h with h | h
  · exact sub_eq_zero.1 ((map_eq_zero _).1 h)
  · omega
end

theorem smallDegreeCoordinate_holds : SmallDegreeCoordinate := by
  classical
  rintro k M _ _ _ _ _ g S ⟨_, _, _, rfl⟩ hS
  have := infinite_places (k := k) (F := M)
  obtain ⟨P, hP⟩ := hS.exists_notMem
  obtain ⟨t, h1, h2, h3⟩ := exists_single_pole_order_le_genus_add_one P
  have hc : ∀ c, t ≠ algebraMap k M c := fun c hc => by rw [hc, ord_const] at h1; omega
  have ht : Transcendental k t := fun ha => by
    obtain ⟨c, h⟩ := const_of_algebraic ha
    exact hc c h
  obtain ⟨hd, hw⟩ := ordw_dx_eq_ord_sub_one P h1.ne
  let E : Dv k M := dw k (dx k M t) + Finsupp.single P ((gen k M : ℤ) + 2)
  have hE : ∀ V, 0 ≤ E V := fun V => by
    simp only [E, Finsupp.add_apply, form_divisor_apply_eq_formOrder]
    by_cases hV : V = P
    · subst hV
      rw [Finsupp.single_eq_same, hw]; omega
    · rw [Finsupp.single_eq_of_ne hV, add_zero]
      exact ordw_dx_nonneg_of_mem V ((mem_iff_ord V t).2 (h3 V hV))
  have hdeg : deg E = 3 * gen k M := by
    simp only [E]
    rw [deg_add, deg_form_divisor_eq_two_genus_sub_two hd, deg_single]; ring
  let val : Place k M → k := fun V => if h : ∃ a, V.1.valuation (t - algebraMap k M a) < 1 then h.choose else 0
  refine ⟨t, E.support.image val, ht, ?_, ?_, fun V hV => (mem_iff_ord V t).2 (h3 V fun e => hP (e ▸ hV)), fun V a ha hv => ?_⟩
  · have h := (poleDivisorDegree_holds₂ t ht).2
    rw [finsum_eq_single _ P fun V hV => by have := h3 V hV; omega] at h
    omega
  · have := card_support_le_deg_of_nonneg₂ E hE
    have := Finset.card_image_le (s := E.support) (f := val)
    omega
  · have hex : ∃ a, V.1.valuation (t - algebraMap k M a) < 1 := ⟨a, hv⟩
    have hva : val V = a := by
      simp only [val, dif_pos hex]
      exact eq_of_valuation_sub_algebraMap_lt_one₅ V t _ _ hex.choose_spec hv
    have h0 : E V = 0 := by
      by_contra h0
      exact ha (Finset.mem_image.2 ⟨V, Finsupp.mem_support_iff.2 h0, hva⟩)
    have ho := ((val_lt_one_iff V _).1 hv).resolve_left (sub_ne_zero.2 (hc a))
    have hx := (ordw_dx_eq_ord_sub_one V (f := t - algebraMap k M a) (by omega)).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at hx
    simp only [E, Finsupp.add_apply, form_divisor_apply_eq_formOrder, hx, Finsupp.single_apply] at h0
    refine isUnif_of_ord V ?_
    split_ifs at h0 <;> omega
end ProPGrothendieck.SurfaceActionWeightCriterion
