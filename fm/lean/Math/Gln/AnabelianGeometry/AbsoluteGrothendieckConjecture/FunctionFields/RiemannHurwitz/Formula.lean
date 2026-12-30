import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality.PullbackDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz.ChainRule

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

section
variable {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem ordw_pullback_local_riemannHurwitz {V' : Place k F'} {V : Place k F} (h : V'.1.comap (algebraMap F F') = V.1) {t : F}
    (ht : IsUnif V t) {f : F} (hf : f ≠ 0) :
    formOrder₂ V' (algebraMap F F' f * dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X))) =
      ord V' (algebraMap F F' t) * formOrder₂ V f + ord V' (algebraMap F F' t) - 1 := by
  have hdt : dx k F t ≠ 0 := dx_ne_zero_of_uniformiser V ht
  have he := one_le_ord_algebraMap_uniformizer h ht
  obtain ⟨hd0, hd⟩ := ordw_dx_eq_ord_sub_one V' (f := algebraMap F F' t) (by omega)
  have hq : f / dx k F t ≠ 0 := div_ne_zero hf hdt
  have heq : algebraMap F F' f * dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X)) =
      algebraMap F F' (f / dx k F t) * dx k F' (algebraMap F F' t) := by
    rw [dx_algebraMap_chain_rule t, map_div₀, ← mul_assoc, div_mul_cancel₀ _ ((_root_.map_ne_zero _).mpr hdt)]
  rw [heq, ordw_mul_eq_ord_add_ordw V' ((_root_.map_ne_zero _).mpr hq) hd0, hd, ord_algebraMap_eq_ord_uniformizer_mul_ord h ht, ← ordw_eq_ord_div_dx_uniformizer V ht]
  ring

theorem riemannHurwitzFormula_holds₃ : RiemannHurwitzFormula k F := by
  intro F' _ _ _ _ _ _ _ _ e he
  set c := dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X)) with hc
  let π : Place k F' → Place k F := placeBelow₄
  have hπ : ∀ V' : Place k F', V'.1.comap (algebraMap F F') = (π V').1 := fun V' => rfl
  have hloc : ∀ V' : Place k F', formOrder₂ V' c = e V' * formOrder₂ (π V') (1 : F) + (e V' - 1) := by
    intro V'
    obtain ⟨t, ht⟩ := exists_isUnif_thm (π V')
    have := ordw_pullback_local_riemannHurwitz (hπ V') ht (one_ne_zero)
    rw [map_one, one_mul] at this
    rw [this, he V' (π V') t (hπ V') ht]
    ring
  have hc0 : c ≠ 0 := by
    obtain ⟨V'⟩ := exists_place (k := k) (F := F')
    obtain ⟨t, ht⟩ := exists_isUnif_thm (π V')
    have h1 := (ordw_dx_eq_ord_sub_one V' (f := algebraMap F F' t) (by have := one_le_ord_algebraMap_uniformizer (hπ V') ht; omega)).1
    rw [dx_algebraMap_chain_rule] at h1
    exact right_ne_zero_of_mul h1
  obtain ⟨hfin1, hsum1⟩ := finsum_pullback_eq_finrank_mul_finsum π hπ e he (fun V => formOrder₂ V (1 : F)) (finite_support_ordw 1)
  have hfin2 : (Function.support fun V' => e V' - 1).Finite := by
    refine ((finite_support_ordw (k := k) (F := F') c).union hfin1).subset fun V' hV' => ?_
    simp only [Function.mem_support, Set.mem_union] at hV' ⊢
    by_contra h
    push Not at h
    apply hV'
    have := hloc V'
    rw [h.1] at this
    rw [h.2] at this
    omega
  refine ⟨hfin2, ?_⟩
  have hdeg' := deg_form_divisor_eq_two_genus_sub_two (k := k) (F := F') hc0
  have hdeg := deg_form_divisor_eq_two_genus_sub_two (k := k) (F := F) (one_ne_zero)
  rw [deg_eq_finsum] at hdeg' hdeg
  simp only [form_divisor_apply_eq_formOrder] at hdeg' hdeg
  rw [← hdeg', ← hdeg, finsum_congr hloc, finsum_add_distrib hfin1 hfin2, hsum1]
end

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
