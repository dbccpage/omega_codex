import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
open Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem algebraMap_C_eq_algebraMap_ratFunc (α : k) : algebraMap k[X] (RatFunc k) (C α) = algebraMap k (RatFunc k) α := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Polynomial.algebraMap_eq]

theorem exists_res_ne_zero_of_pole (α : k) (h : RatFunc k) (hd : (X - C α) ∣ h.denom) :
    ∃ j : ℕ, res (X - C α) (algebraMap k[X] (RatFunc k) ((X - C α) ^ j) * h) ≠ 0 := by
  have hp : (X - C α).Monic := monic_X_sub_C α
  have hirr : Irreducible (X - C α) := irreducible_X_sub_C α
  have hB0 : h.denom ≠ 0 := RatFunc.denom_ne_zero h
  obtain ⟨B0, hB, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h.denom hB0 α
  have hm : 0 < h.denom.rootMultiplicity α := (rootMultiplicity_pos hB0).2 (dvd_iff_isRoot.1 hd)
  obtain ⟨m, hm'⟩ : ∃ m, h.denom.rootMultiplicity α = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hm'] at hB
  have hA : ¬ (X - C α) ∣ h.num := fun hA =>
    hirr.not_isUnit ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd' hA hd)
  have hAα : h.num.eval α ≠ 0 := fun h0 => hA (dvd_iff_isRoot.2 h0)
  have hB0α : B0.eval α ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  have hB0ne : B0 ≠ 0 := fun h0 => hB0α (by rw [h0, eval_zero])
  set r : k := h.num.eval α / B0.eval α with hr
  have hr0 : r ≠ 0 := div_ne_zero hAα hB0α
  have hroot : (h.num - C r * B0).IsRoot α := by
    simp only [IsRoot, eval_sub, eval_mul, eval_C, hr]
    field_simp
    ring
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 hroot
  refine ⟨m, ?_⟩
  have hpne : algebraMap k[X] (RatFunc k) (X - C α) ≠ 0 := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)
  have hB0ne' : algebraMap k[X] (RatFunc k) B0 ≠ 0 := RatFunc.algebraMap_ne_zero hB0ne
  have e1 : algebraMap k[X] (RatFunc k) ((X - C α) ^ m) * h =
      algebraMap k (RatFunc k) r * (algebraMap k[X] (RatFunc k) (X - C α))⁻¹ +
        algebraMap k[X] (RatFunc k) Q / algebraMap k[X] (RatFunc k) B0 := by
    have hnum : algebraMap k[X] (RatFunc k) h.num = algebraMap k (RatFunc k) r * algebraMap k[X] (RatFunc k) B0 +
        algebraMap k[X] (RatFunc k) (X - C α) * algebraMap k[X] (RatFunc k) Q := by
      rw [← algebraMap_C_eq_algebraMap_ratFunc, ← map_mul, ← map_mul, ← map_add, ← hQ]
      ring_nf
    conv_lhs => rw [← RatFunc.num_div_denom h, hB]
    rw [map_mul, map_pow, map_pow, hnum]
    field_simp
    ring
  rw [e1, principal_res_add hp hirr, res_eq_zero_of_not_dvd_thm hp hirr
    (algebraMap k[X] (RatFunc k) Q / algebraMap k[X] (RatFunc k) B0)
    (fun hdv => hnd (hdv.trans (RatFunc.denom_div_dvd Q B0))), add_zero, ← Algebra.smul_def,
    principal_res_smul hp hirr, res_X_sub_C_inv_thm, mul_one]
  exact hr0

theorem algebraMap_X_sub_C_eq (α : k) : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X - C α)) =
    algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α := by
  rw [map_sub, RatFunc.algebraMap_X, algebraMap_C_eq_algebraMap_ratFunc, map_sub, ← IsScalarTower.algebraMap_apply]

theorem not_liesOverInfty_of_liesOver {Q : Place k F} {α : k} (h : LiesOver Q (X - C α)) : ¬ LiesOverInfty Q := by
  intro hinf
  have h1 : Q.1.valuation (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α) < 1 := by
    have := h
    unfold LiesOver at this
    rw [algebraMap_X_sub_C_eq] at this
    exact this
  have h2 : Q.1.valuation (algebraMap k F α) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 α)
  have e : algebraMap (RatFunc k) F RatFunc.X =
      (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α) + algebraMap k F α := by ring
  have h3 := Valuation.map_add Q.1.valuation (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α)
    (algebraMap k F α)
  rw [← e] at h3
  have h4 : Q.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ≤ 1 := le_trans h3 (max_le h1.le h2)
  exact absurd hinf (not_lt.2 h4)

theorem algebraMap_polynomial_mem_of_not_liesOverInfty {W : Place k F} (hW : ¬ LiesOverInfty W) (q : k[X]) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ∈ W.1 := by
  have hx : algebraMap (RatFunc k) F RatFunc.X ∈ W.1 :=
    (W.1.valuation_le_one_iff _).1 (not_lt.1 hW)
  induction q using Polynomial.induction_on with
  | C c => rw [algebraMap_C_eq_algebraMap_ratFunc, ← IsScalarTower.algebraMap_apply]; exact W.2.1 c
  | add p q hp hq => rw [map_add, map_add]; exact W.1.add_mem _ _ hp hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X]
    exact W.1.mul_mem _ _ h hx

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
