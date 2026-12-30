import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Monogenic.Places

namespace PadicSections
namespace V

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def MemLocalRingAtZero (x a : F) : Prop :=
  ∃ p q : Polynomial k, q.eval 0 ≠ 0 ∧ Polynomial.aeval x q * a = Polynomial.aeval x p

theorem exists_dual_of_differential_ne_zero {x : F} (hx : O.dd (k := k) x ≠ 0) :
    ∃ ψ : Module.Dual F (KaehlerDifferential k F), ψ (O.dd (k := k) x) = 1 := by
  have : ¬ ∀ ψ : Module.Dual F (KaehlerDifferential k F), ψ (O.dd (k := k) x) = 0 :=
    fun h => hx ((Module.forall_dual_apply_eq_zero_iff F _).1 h)
  obtain ⟨ψ, hψ⟩ := not_forall.1 this
  exact ⟨(ψ (O.dd (k := k) x))⁻¹ • ψ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hψ]⟩

theorem valuation_aeval_eq_one_of_eval_zero_ne (V : HPlace k F) {x : F} (hx : V.1.valuation x < 1) {q : Polynomial k}
    (hq : q.eval 0 ≠ 0) : V.1.valuation (Polynomial.aeval x q) = 1 :=
  valuation_aeval_eq_one_of_eval_ne_zero₄ V (c := 0) (by rw [map_zero, sub_zero]; exact hx) q hq

theorem regular_of_memLocalRingAtZero (V : HPlace k F) {x a : F} (hx : V.1.valuation x < 1)
    (ha : MemLocalRingAtZero (k := k) x a) : V.1.valuation a ≤ 1 := by
  obtain ⟨p, q, hq, h⟩ := ha
  have h1 := valuation_aeval_eq_one_of_eval_zero_ne V hx hq
  have h2 : V.1.valuation (Polynomial.aeval x p) ≤ 1 := valuation_aeval_le_one₄ V hx.le p
  rw [← h, map_mul, h1, one_mul] at h2
  exact h2

theorem derivation_regular_of_memLocalRingAtZero (V : HPlace k F) {x a : F} (hx : V.1.valuation x < 1)
    (δ : Derivation k F F) (hδ : δ x = 1)
    (ha : MemLocalRingAtZero (k := k) x a) : V.1.valuation (δ a) ≤ 1 := by
  have hai := regular_of_memLocalRingAtZero V hx ha
  obtain ⟨p, q, hq, h⟩ := ha
  have h1 := valuation_aeval_eq_one_of_eval_zero_ne V hx hq
  have e := congrArg δ h
  rw [Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval, hδ, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e
  have e2 : Polynomial.aeval x q * δ a =
      Polynomial.aeval x (Polynomial.derivative p) - a * Polynomial.aeval x (Polynomial.derivative q) := by
    rw [← e]; ring
  have hm : Polynomial.aeval x q * δ a ∈ V.1 := by
    rw [e2]
    refine V.1.sub_mem ((V.1.valuation_le_one_iff _).1 (valuation_aeval_le_one₄ V hx.le _)) ?_
    exact V.1.mul_mem _ _ ((V.1.valuation_le_one_iff _).1 hai)
      ((V.1.valuation_le_one_iff _).1 (valuation_aeval_le_one₄ V hx.le _))
  have hv := (V.1.valuation_le_one_iff _).2 hm
  rwa [map_mul, h1, one_mul] at hv

theorem valuation_derivative_eq_one_of_approx {V : HPlace k F} {t θ w : F} {c : k} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : IsLaurentExpansionAt V t φ)
    (hθ : V.1.valuation (θ - algebraMap k F c - t) ≤ V.1.valuation t ^ 2)
    (hw : ∀ n : ℤ, (φ w).coeff n = ((n + 1 : ℤ) : k) * (φ θ).coeff (n + 1)) :
    V.1.valuation w = 1 := by
  have hco : ∀ n : ℤ, n < 2 → (φ (θ - algebraMap k F c - t)).coeff n = 0 := fun n hn =>
    (valuation_le_pow_iff_laurent_coeff_eq_zero hφ (θ - algebraMap k F c - t) 2).1 hθ n (by exact_mod_cast hn)
  have hexp : φ (θ - algebraMap k F c - t) = φ θ - HahnSeries.single 0 c - HahnSeries.single 1 1 := by
    rw [map_sub, map_sub, AlgHom.commutes, hφ.2.1, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      LaurentSeriesX]
  have hθneg : ∀ n : ℤ, n < 0 → (φ θ).coeff n = 0 := by
    intro n hn
    have h0 := hco n (by omega)
    rw [hexp, HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega),
      HahnSeries.coeff_single_of_ne (by omega), sub_zero, sub_zero] at h0
    exact h0
  have hθ1 : (φ θ).coeff 1 = 1 := by
    have h0 := hco 1 (by norm_num)
    rw [hexp, HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by norm_num),
      HahnSeries.coeff_single_same, sub_zero, sub_eq_zero] at h0
    exact h0
  have hneg : ∀ n : ℤ, n < 0 → (φ w).coeff n = 0 := by
    intro n hn
    rw [hw n]
    by_cases h : n = -1
    · subst h; simp
    · rw [hθneg (n + 1) (by omega), mul_zero]
  have h1 : V.1.valuation w ≤ 1 := (hφ.2.2 w).2 hneg
  have hc0 : (φ w).coeff 0 = 1 := by
    rw [hw 0, zero_add, hθ1]; simp
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h2 : V.1.valuation w ≤ V.1.valuation t ^ (1 : ℕ) := by rw [pow_one]; exact hφ.1.2 w hlt
  have h3 := (valuation_le_pow_iff_laurent_coeff_eq_zero hφ w 1).1 h2 0 (by norm_num)
  rw [hc0] at h3
  exact one_ne_zero h3

end V
end PadicSections
