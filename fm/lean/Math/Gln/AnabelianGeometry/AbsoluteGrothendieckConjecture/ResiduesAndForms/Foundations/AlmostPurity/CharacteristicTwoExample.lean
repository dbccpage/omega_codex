import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.PerfectClosureInvolution

open scoped NNReal
open Polynomial

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

noncomputable section

theorem wτe_ne_one : wτe ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : perfectClosureRatFuncZModTwo ≃+* perfectClosureRatFuncZModTwo => f (PerfectClosure.of ratFuncZModTwo 2 (algebraMap (ZMod 2)[X] ratFuncZModTwo (X : (ZMod 2)[X])))) h
  change wτ (PerfectClosure.of ratFuncZModTwo 2 (algebraMap (ZMod 2)[X] ratFuncZModTwo (X : (ZMod 2)[X]))) = PerfectClosure.of ratFuncZModTwo 2 (algebraMap (ZMod 2)[X] ratFuncZModTwo (X : (ZMod 2)[X])) at h1
  rw [wτ_of] at h1
  have h2 : wσ (algebraMap (ZMod 2)[X] ratFuncZModTwo (X : (ZMod 2)[X])) = algebraMap (ZMod 2)[X] ratFuncZModTwo (X + C 1) := by
    have := wσ_div (X : (ZMod 2)[X]) 1
    simp only [map_one, div_one] at this
    rw [this, wφ_apply, X_comp]
  rw [h2] at h1
  have h3 := (PerfectClosure.of ratFuncZModTwo 2).injective h1
  have h4 := IsFractionRing.injective (ZMod 2)[X] ratFuncZModTwo h3
  have h5 : (C 1 : (ZMod 2)[X]) = 0 := by
    have := congrArg (fun q => q - (X : (ZMod 2)[X])) h4
    simp at this
  exact one_ne_zero (C_injective (h5.trans C_0.symm))

theorem wτe_sq : wτe ^ 2 = 1 := by
  ext y
  rw [pow_two]
  show wτ (wτ y) = y
  exact wτ_invol_apply y

theorem wτe_order : orderOf wτe = 2 := orderOf_eq_prime wτe_sq wτe_ne_one

def wStab : Subgroup (perfectClosureRatFuncZModTwo ≃+* perfectClosureRatFuncZModTwo) where
  carrier := {f | ∀ y, perfectClosureValuation (f y) = perfectClosureValuation y}
  one_mem' := fun y => rfl
  mul_mem' := by
    intro f g hf hg y
    show perfectClosureValuation (f (g y)) = perfectClosureValuation y
    rw [hf, hg]
  inv_mem' := by
    intro f hf y
    show perfectClosureValuation (f.symm y) = perfectClosureValuation y
    have := hf (f.symm y)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm

theorem zpowers_le_stab : Subgroup.zpowers wτe ≤ wStab :=
  (Subgroup.zpowers_le).2 (fun y => by rw [wτe_apply]; exact perfectClosureValuation_τ y)

theorem perfectClosureValuation_inv_X_nontrivial : 0 < perfectClosureValuation (PerfectClosure.of ratFuncZModTwo 2 (RatFunc.X)⁻¹) ∧
    perfectClosureValuation (PerfectClosure.of ratFuncZModTwo 2 (RatFunc.X)⁻¹) < 1 := by
  classical
  have hX : (RatFunc.X : ratFuncZModTwo)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  rw [perfectClosureValuation_of]
  simp only [wv0, Valuation.map_apply, RatFunc.inftyValuation_apply]
  rw [RatFunc.inftyValuation_of_nonzero _ hX, RatFunc.intDegree_inv, RatFunc.intDegree_X]
  refine ⟨WithZeroMulInt.toNNReal_pos _ (WithZero.exp_ne_zero), ?_⟩
  rw [WithZeroMulInt.toNNReal_lt_one_iff one_lt_two, ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  norm_num

theorem exists_perfect_charTwo_invariant_valuation_involution :
    ∃ (L : Type) (_ : Field L) (_ : CharP L 2) (_ : PerfectRing L 2)
      (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G L)
      (_ : FaithfulSMul G L) (v : Valuation L ℝ≥0),
      Fintype.card G = 2 ∧ (∃ x : L, 0 < v x ∧ v x < 1) ∧ ∀ (g : G) (x : L), v (g • x) = v x := by
  have hfin : Finite (Subgroup.zpowers wτe) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, wτe_order]; norm_num)
  let _ : Fintype (Subgroup.zpowers wτe) := Fintype.ofFinite _
  refine ⟨perfectClosureRatFuncZModTwo, inferInstance, inferInstance, inferInstance, Subgroup.zpowers wτe, inferInstance,
    inferInstance, inferInstance, inferInstance, perfectClosureValuation, ?_, ⟨_, perfectClosureValuation_inv_X_nontrivial⟩, ?_⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_zpowers, wτe_order]
  · intro g x
    exact zpowers_le_stab g.2 x

end

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
