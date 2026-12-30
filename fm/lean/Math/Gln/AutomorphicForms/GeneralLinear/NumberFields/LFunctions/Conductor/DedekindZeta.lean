import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.FunctionalEquationUniqueness
import Gln.GaussianModel.Foundations.Hecke.LFunctions.FunctionalEquation

open NumberField Complex RamanujanSelberg GaussianFoundations.Statement
open scoped ComplexConjugate

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground eqn
open GeneralLinearForms.SelbergMembership (ig)

theorem s_zeta : St_zeta := fun K _ _ => by
  obtain ⟨m, τ, ξ, -, -, d, -, ⟨ε, f⟩, e⟩ := (1 : Hecke K).exists_xi (Hecke.primitive_of_top _ Hecke.one_𝔪)
  have l : ((1 : Hecke K).level : ℝ) = |(discr K : ℝ)| := by simp [Hecke.level, Hecke.one_𝔪, Nat.cast_natAbs]
  have N0 : 0 < |(discr K : ℝ)| := l ▸ Nat.cast_pos.2 (Hecke.level_pos 1)
  have P (s : ℂ) : ((s - τ * I) * (s - τ * I - 1)) ^ m = pole (.replicate m τ) s := by simp [pole, sub_right_comm]
  refine ⟨(1 : Hecke K).shifts, ε, ⟨1, by simp [ch]⟩, fun x hx => ?_, N0, ?_, .replicate m τ, ξ, d, f, fun s hs => ?_⟩
  · simp only [Hecke.shifts, Multiset.mem_sum, Multiset.mem_map] at hx
    obtain ⟨v, -, i, -, rfl⟩ := hx
    exact add_nonneg (Hecke.shift_re 1 v) i.cast_nonneg
  · have t : 1 < re 2 := by simp
    have z : ‖ξ 2‖ ≠ 0 := norm_ne_zero_iff.2 (e t ▸ mul_ne_zero (P 2 ▸ pole_ne _ t) (mul_ne_zero (Hecke.factor_ne_zero _ (one_pos.trans t)) (Hecke.series_ne_zero _ t)))
    have x := congrArg norm (f 2)
    rw [f (1 - conj 2)] at x
    simp only [norm_mul, norm_conj, map_sub, map_one, conj_conj, sub_sub_cancel, ← mul_assoc] at x
    nlinarith [mul_right_cancel₀ z ((one_mul _).trans x), norm_nonneg ε]
  · have t := one_lt_two.trans hs
    have g : ig (1 : Hecke K).shifts s = ((1 : Hecke K).gamma s)⁻¹ := by
      rw [ig, Multiset.prod_map_inv, Hecke.shifts, Finset.sum, ← Multiset.join, ← Multiset.bind, Multiset.map_bind, Multiset.prod_bind]
      simp only [Multiset.map_map]; rfl
    convert (1 : Hecke K).hasProd t using 1
    · funext v
      simp [eulerFactorPolynomial, ch, q, Hecke.term_apply, Hecke.one_χ v.ne_bot, cpow_neg]
    · have := (1 : Hecke K).gamma_ne_zero (one_pos.trans t)
      rw [e t, P, g, Hecke.factor, l, div_eq_iff (mul_ne_zero (Link.G.pow_ne N0 _) (pole_ne _ t)), Hecke.ofReal_cpow_eq N0, div_mul_eq_mul_div, mul_div_assoc]
      field_simp

end GeneralLinearForms.EpsilonFactors₂
