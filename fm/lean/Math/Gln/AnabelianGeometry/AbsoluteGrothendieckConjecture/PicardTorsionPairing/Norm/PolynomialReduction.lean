import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FunctionValues
import Mathlib.LinearAlgebra.Lagrange

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

omit [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
theorem mem_lifts_of_forall_eval_mem_place (V : Place k F) (P : F[X]) (h : ∀ c : k, P.eval (algebraMap k F c) ∈ V.1) :
    P ∈ lifts (algebraMap V.1 F) := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq k (P.natDegree + 1)
  have hC : ∀ x : F, x ∈ V.1 → C x ∈ (mapRingHom (algebraMap V.1 F)).range := fun x hx =>
    ⟨C ⟨x, hx⟩, by simp⟩
  have hX : (X : F[X]) ∈ (mapRingHom (algebraMap V.1 F)).range := ⟨X, by simp⟩
  have h1 : P ∈ (mapRingHom (algebraMap V.1 F)).range := by
    rw [Lagrange.eq_interpolate (s := s) (v := algebraMap k F) (f := P) (algebraMap k F).injective.injOn
      (by rw [hs]; exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _)),
      Lagrange.interpolate_apply]
    refine sum_mem fun i _ => mul_mem (hC _ (h i)) (prod_mem fun j _ => mul_mem (hC _ ?_) (sub_mem hX (hC _ (V.2.1 j))))
    rw [← map_sub, ← map_inv₀]
    exact V.2.1 _
  exact h1

def placeResidueMap₂ (V : Place k F) : V.1 →+* k where
  toFun x := val V (x : F)
  map_one' := val_one V
  map_zero' := val_zero V
  map_mul' x y := val_mul V ((mem_iff_ord V _).1 x.2) ((mem_iff_ord V _).1 y.2)
  map_add' x y := val_add V ((mem_iff_ord V _).1 x.2) ((mem_iff_ord V _).1 y.2)

theorem exists_monic_reduction_at_place (V : Place k F) {P : F[X]} (hm : P.Monic) (h : ∀ c : k, P.eval (algebraMap k F c) ∈ V.1) :
    ∃ R : k[X], R.Monic ∧ R.natDegree = P.natDegree ∧ (∀ i : ℕ, R.coeff i = val V (P.coeff i)) ∧
      ∀ c : k, R.eval c = val V (P.eval (algebraMap k F c)) := by
  obtain ⟨q, hq, hd, hqm⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_forall_eval_mem_place V P h) hm
  refine ⟨q.map (placeResidueMap₂ V), hqm.map _, by rw [hqm.natDegree_map, hd], fun i => ?_, fun c => ?_⟩
  · rw [← hq, coeff_map, coeff_map]; rfl
  · set x : V.1 := ⟨algebraMap k F c, V.2.1 c⟩ with hx
    have e1 : c = placeResidueMap₂ V x := (val_const V c).symm
    have e2 : algebraMap k F c = algebraMap V.1 F x := rfl
    rw [← hq, e2, eval_map, eval_map, eval₂_at_apply]
    conv_lhs => rw [e1]
    rw [eval₂_at_apply]; rfl

theorem val_coeff_eq_zero_of_lt (V : Place k F) {t : F} (ht : IsUnif V t) (P : F[X]) (e : ℕ)
    (h : ∀ c : k, P.eval (algebraMap k F c * t) * (t ^ e)⁻¹ ∈ V.1) {i : ℕ} (hi : i < e) : val V (P.coeff i) = 0 := by
  have h1 := mem_lifts_of_forall_eval_mem_place V (P.comp (C t * X) * C (t ^ e)⁻¹) fun c => by
    rw [eval_mul, eval_comp, eval_mul, eval_C, eval_C, eval_X, mul_comm t]; exact h c
  obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 h1 i
  have h2 : P.coeff i * t ^ i * (t ^ e)⁻¹ ∈ V.1 := by
    rw [coeff_mul_C, comp_C_mul_X_coeff] at hx
    rw [← hx]; exact x.2
  by_cases h0 : P.coeff i = 0
  · rw [h0, val_zero]
  have ht0 := ht.1
  rw [mem_iff_ord, ord_mul V (mul_ne_zero h0 (pow_ne_zero _ ht0)) (inv_ne_zero (pow_ne_zero _ ht0)),
    ord_mul V h0 (pow_ne_zero _ ht0), ord_inv, ord_pow, ord_pow, ord_unif V ht] at h2
  exact val_eq_zero V (by omega)

end
end AbsoluteGrothendieck.PicTorsionPairing
