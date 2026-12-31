import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.PerfectClosureValuation

open scoped NNReal nonZeroDivisors
open Polynomial

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

noncomputable section

def wφ : (ZMod 2)[X] →+* (ZMod 2)[X] := Polynomial.compRingHom (X + C 1)

theorem wφ_apply (q : (ZMod 2)[X]) : wφ q = q.comp (X + C 1) := rfl

theorem wφ_invol (q : (ZMod 2)[X]) : wφ (wφ q) = q := by
  rw [wφ_apply, wφ_apply, Polynomial.comp_assoc]
  have h : (X + C 1 : (ZMod 2)[X]).comp (X + C 1) = X := by
    rw [add_comp, X_comp, C_comp, add_assoc, ← C_add]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, C_0, add_zero]
  rw [h, comp_X]

theorem wφ_natDegree (q : (ZMod 2)[X]) : (wφ q).natDegree = q.natDegree := by
  rw [wφ_apply, natDegree_comp, natDegree_X_add_C, mul_one]

theorem nonZeroDivisors_le_comap_translation : (ZMod 2)[X]⁰ ≤ ((ZMod 2)[X]⁰).comap wφ := by
  intro q hq
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hq
  intro h0; apply hq; rw [← wφ_invol q, h0, map_zero]

def wσ : ratFuncZModTwo →+* ratFuncZModTwo := RatFunc.mapRingHom wφ nonZeroDivisors_le_comap_translation

theorem wσ_div (a b : (ZMod 2)[X]) :
    wσ (algebraMap _ ratFuncZModTwo a / algebraMap _ ratFuncZModTwo b) = algebraMap _ ratFuncZModTwo (wφ a) / algebraMap _ ratFuncZModTwo (wφ b) :=
  RatFunc.map_apply_div wφ nonZeroDivisors_le_comap_translation a b

theorem wσ_invol (x : ratFuncZModTwo) : wσ (wσ x) = x := by
  rw [← RatFunc.num_div_denom x, wσ_div, wσ_div, wφ_invol, wφ_invol]

theorem intDegree_div_poly (a b : (ZMod 2)[X]) (ha : a ≠ 0) (hb : b ≠ 0) :
    (algebraMap _ ratFuncZModTwo a / algebraMap _ ratFuncZModTwo b).intDegree = (a.natDegree : ℤ) - b.natDegree := by
  have ha' : algebraMap _ ratFuncZModTwo a ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact ha
  have hb' : (algebraMap _ ratFuncZModTwo b)⁻¹ ≠ 0 := by
    rw [Ne, inv_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
  rw [div_eq_mul_inv, RatFunc.intDegree_mul ha' hb', RatFunc.intDegree_inv,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, sub_eq_add_neg]

theorem valuation_translation_ratFuncZModTwo (x : ratFuncZModTwo) : wv0 (wσ x) = wv0 x := by
  classical
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hσx : wσ x ≠ 0 := by
    intro h0; apply hx; rw [← wσ_invol x, h0, map_zero]
  have hdeg : (wσ x).intDegree = x.intDegree := by
    have hn : x.num ≠ 0 := RatFunc.num_ne_zero hx
    have hd : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hn' : wφ x.num ≠ 0 := by intro h0; apply hn; rw [← wφ_invol x.num, h0, map_zero]
    have hd' : wφ x.denom ≠ 0 := by intro h0; apply hd; rw [← wφ_invol x.denom, h0, map_zero]
    conv_lhs => rw [← RatFunc.num_div_denom x, wσ_div]
    conv_rhs => rw [← RatFunc.num_div_denom x]
    rw [intDegree_div_poly _ _ hn' hd', intDegree_div_poly _ _ hn hd, wφ_natDegree, wφ_natDegree]
  simp only [wv0, Valuation.map_apply, RatFunc.inftyValuation_apply]
  rw [RatFunc.inftyValuation_of_nonzero _ hx, RatFunc.inftyValuation_of_nonzero _ hσx, hdeg]

def wτ : perfectClosureRatFuncZModTwo →+* perfectClosureRatFuncZModTwo := PerfectClosure.lift ratFuncZModTwo 2 perfectClosureRatFuncZModTwo ((PerfectClosure.of ratFuncZModTwo 2).comp wσ)

theorem wτ_of (x : ratFuncZModTwo) : wτ (PerfectClosure.of ratFuncZModTwo 2 x) = PerfectClosure.of ratFuncZModTwo 2 (wσ x) := by
  have := (PerfectClosure.lift ratFuncZModTwo 2 perfectClosureRatFuncZModTwo).symm_apply_apply ((PerfectClosure.of ratFuncZModTwo 2).comp wσ)
  exact DFunLike.congr_fun this x

theorem wτ_invol : wτ.comp wτ = RingHom.id perfectClosureRatFuncZModTwo := by
  apply (PerfectClosure.lift ratFuncZModTwo 2 perfectClosureRatFuncZModTwo).symm.injective
  ext x
  show wτ (wτ (PerfectClosure.of ratFuncZModTwo 2 x)) = PerfectClosure.of ratFuncZModTwo 2 x
  rw [wτ_of, wτ_of, wσ_invol]

theorem wτ_invol_apply (y : perfectClosureRatFuncZModTwo) : wτ (wτ y) = y := DFunLike.congr_fun wτ_invol y

def wτe : perfectClosureRatFuncZModTwo ≃+* perfectClosureRatFuncZModTwo where
  toFun := wτ
  invFun := wτ
  left_inv := wτ_invol_apply
  right_inv := wτ_invol_apply
  map_mul' := map_mul wτ
  map_add' := map_add wτ

theorem wτe_apply (y : perfectClosureRatFuncZModTwo) : wτe y = wτ y := rfl

theorem perfectClosureValuation_τ (y : perfectClosureRatFuncZModTwo) : perfectClosureValuation (wτ y) = perfectClosureValuation y := by
  induction y using PerfectClosure.induction_on with
  | _ q =>
  obtain ⟨n, x⟩ := q
  have h1 : (frobenius perfectClosureRatFuncZModTwo 2)^[n] (PerfectClosure.mk ratFuncZModTwo 2 (n, x)) = PerfectClosure.of ratFuncZModTwo 2 x :=
    PerfectClosure.iterate_frobenius_mk ratFuncZModTwo 2 n x
  have h2 : (frobenius perfectClosureRatFuncZModTwo 2)^[n] (wτ (PerfectClosure.mk ratFuncZModTwo 2 (n, x))) =
      PerfectClosure.of ratFuncZModTwo 2 (wσ x) := by
    rw [← RingHom.map_iterate_frobenius, h1, wτ_of]
  rw [iterate_frobenius] at h1 h2
  have e1 := congrArg perfectClosureValuation h1
  have e2 := congrArg perfectClosureValuation h2
  rw [map_pow, perfectClosureValuation_of] at e1 e2
  rw [valuation_translation_ratFuncZModTwo, ← e1] at e2
  exact (pow_left_inj₀ (by positivity) (by positivity) (pow_ne_zero _ two_ne_zero)).1 e2

end

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
