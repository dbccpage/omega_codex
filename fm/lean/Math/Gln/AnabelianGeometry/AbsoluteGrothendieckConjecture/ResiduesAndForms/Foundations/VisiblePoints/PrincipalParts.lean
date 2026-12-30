import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.PrincipalParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalPointResidues

open Polynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

variable {k₀ : Type} [Field k₀]

theorem algebraMap_X_sub_C_ne_zero₂ (a : k₀) : algebraMap k₀[X] (RatFunc k₀) (X - C a) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective k₀[X] (RatFunc k₀))]
  exact X_sub_C_ne_zero a

theorem principalParts_eq_zero_of_sum_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → k₀)
    (ht : Function.Injective t) (c : ι → k₀) (P : k₀[X])
    (h : algebraMap k₀[X] (RatFunc k₀) P +
      ∑ q, RatFunc.C (c q) / algebraMap k₀[X] (RatFunc k₀) (X - C (t q)) = 0) :
    P = 0 ∧ ∀ q, c q = 0 := by
  set A := algebraMap k₀[X] (RatFunc k₀) with hA
  have hinj : Function.Injective A := IsFractionRing.injective _ _
  set Pr : k₀[X] := ∏ q, (X - C (t q)) with hPr
  set E : ι → k₀[X] := fun q => ∏ q' ∈ Finset.univ.erase q, (X - C (t q')) with hE
  have hPrE : ∀ q, Pr = (X - C (t q)) * E q := fun q =>
    (Finset.mul_prod_erase Finset.univ (fun q' => X - C (t q')) (Finset.mem_univ q)).symm
  have key : A (P * Pr + ∑ q, C (c q) * E q) = 0 := by
    have e : A (P * Pr + ∑ q, C (c q) * E q) = A Pr *
        (A P + ∑ q, RatFunc.C (c q) / A (X - C (t q))) := by
      rw [mul_add, Finset.mul_sum, map_add, map_mul, map_sum, mul_comm (A P)]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hPrE q, map_mul, map_mul, ← RatFunc.algebraMap_C]
      simp only [hA]
      have hne := algebraMap_X_sub_C_ne_zero₂ (t q)
      rw [mul_comm (algebraMap k₀[X] (RatFunc k₀) (X - C (t q))), mul_assoc,
        mul_div_cancel₀ _ hne, mul_comm]
    rw [e, h, mul_zero]
  rw [← map_zero A] at key
  have hpoly := hinj key
  have hc : ∀ q, c q = 0 := by
    intro q0
    have ev := congrArg (eval (t q0)) hpoly
    rw [eval_add, eval_mul, eval_finsetSum, eval_zero] at ev
    have h0 : eval (t q0) Pr = 0 := by
      rw [hPrE q0, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    rw [h0, mul_zero, zero_add, Finset.sum_eq_single q0] at ev
    · rw [eval_mul, eval_C] at ev
      have hne : eval (t q0) (E q0) ≠ 0 := by
        rw [hE, eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun q' hq' => ?_
        rw [eval_sub, eval_X, eval_C, sub_ne_zero]
        exact fun e => (Finset.ne_of_mem_erase hq') (ht e).symm
      exact (mul_eq_zero.mp ev).resolve_right hne
    · intro q _ hq
      rw [eval_mul, hE, eval_prod, Finset.prod_eq_zero (i := q0)
        (Finset.mem_erase.mpr ⟨fun e => hq e.symm, Finset.mem_univ _⟩)
        (by rw [eval_sub, eval_X, eval_C, sub_self]), mul_zero]
    · intro hq; exact absurd (Finset.mem_univ q0) hq
  refine ⟨?_, hc⟩
  simp only [hc, map_zero, zero_mul, Finset.sum_const_zero, add_zero] at hpoly
  have hPr0 : Pr ≠ 0 := (monic_prod_of_monic _ _ fun q _ => monic_X_sub_C (t q)).ne_zero
  exact (mul_eq_zero.mp hpoly).resolve_right hPr0

theorem principalParts_unique {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → k₀)
    (ht : Function.Injective t) (c c' : ι → k₀) (P P' : k₀[X])
    (h : algebraMap k₀[X] (RatFunc k₀) P +
        ∑ q, RatFunc.C (c q) / algebraMap k₀[X] (RatFunc k₀) (X - C (t q)) =
      algebraMap k₀[X] (RatFunc k₀) P' +
        ∑ q, RatFunc.C (c' q) / algebraMap k₀[X] (RatFunc k₀) (X - C (t q))) :
    P = P' ∧ c = c' := by
  have h0 : algebraMap k₀[X] (RatFunc k₀) (P - P') +
      ∑ q, RatFunc.C ((c - c') q) / algebraMap k₀[X] (RatFunc k₀) (X - C (t q)) = 0 := by
    have e : ∀ q, RatFunc.C ((c - c') q) / algebraMap k₀[X] (RatFunc k₀) (X - C (t q)) =
        RatFunc.C (c q) / algebraMap k₀[X] (RatFunc k₀) (X - C (t q)) -
          RatFunc.C (c' q) / algebraMap k₀[X] (RatFunc k₀) (X - C (t q)) := fun q => by
      rw [Pi.sub_apply, map_sub RatFunc.C (c q) (c' q), sub_div]
    rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_sub_distrib,
      map_sub (algebraMap k₀[X] (RatFunc k₀)) P P']
    linear_combination h
  obtain ⟨hP, hc⟩ := principalParts_eq_zero_of_sum_eq_zero t ht (c - c') (P - P') h0
  exact ⟨sub_eq_zero.mp hP, funext fun q => sub_eq_zero.mp (hc q)⟩

section Res

variable [CharZero k₀]

theorem res_X_sub_C_algebraMap_polynomial (a : k₀) (P : k₀[X]) :
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (X - C a) (algebraMap k₀[X] (RatFunc k₀) P) = 0 := by
  refine AbsoluteGrothendieck.ResiduesAndForms.C.Res.res_eq_zero_of_not_dvd_thm (monic_X_sub_C a) (irreducible_X_sub_C a) _ ?_
  rw [RatFunc.denom_algebraMap]
  exact fun h => not_isUnit_X_sub_C a (isUnit_of_dvd_one h)

open scoped Classical in
theorem res_X_sub_C_simple_pole (a b c : k₀) :
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (X - C a) (RatFunc.C c / algebraMap k₀[X] (RatFunc k₀) (X - C b)) =
      if b = a then c else 0 := by
  rw [← RatFunc.algebraMap_C]
  split_ifs with hab
  · subst hab
    have e := AbsoluteGrothendieck.ResiduesAndForms.C.Res.res_X_sub_C_div_pow_thm b (C c) (m := 1) le_rfl
    rw [pow_one] at e
    rw [e]
    simp
  · refine AbsoluteGrothendieck.ResiduesAndForms.C.Res.res_eq_zero_of_not_dvd_thm (monic_X_sub_C a) (irreducible_X_sub_C a) _ ?_
    intro hd
    have h2 := hd.trans (RatFunc.denom_div_dvd (C c) (X - C b))
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero] at h2
    exact hab h2.symm

theorem res_polynomial_add_sum_simple_poles {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → k₀)
    (ht : Function.Injective t) (c : ι → k₀) (P : k₀[X]) (q₀ : ι) :
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (X - C (t q₀)) (algebraMap k₀[X] (RatFunc k₀) P +
      ∑ q, RatFunc.C (c q) / algebraMap k₀[X] (RatFunc k₀) (X - C (t q))) = c q₀ := by
  let ρ : RatFunc k₀ →+ k₀ := AddMonoidHom.mk' (AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (X - C (t q₀)))
    (AbsoluteGrothendieck.ResiduesAndForms.C.Res.principal_res_add (monic_X_sub_C _) (irreducible_X_sub_C _))
  have e : ∀ g, AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (X - C (t q₀)) g = ρ g := fun _ => rfl
  rw [e, map_add, map_sum]
  simp only [← e, res_X_sub_C_algebraMap_polynomial, res_X_sub_C_simple_pole, zero_add]
  rw [Finset.sum_eq_single q₀ (fun q _ hq => if_neg (fun e => hq (ht e)))
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

end Res

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
