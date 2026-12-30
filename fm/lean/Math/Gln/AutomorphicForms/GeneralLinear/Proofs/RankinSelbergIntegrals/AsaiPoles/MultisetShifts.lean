import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.EulerFactorNonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPolesTheorem
open GeneralLinearForms.SatakeSystemBackground

theorem tensor_map_mul_right₃ (x y : Multiset ℂ) (c : ℂ) : ten x (y.map (· * c)) = (ten x y).map (· * c) := by
  unfold ten
  rw [Multiset.map_bind]
  congr 1; funext z
  simp only [Multiset.map_map, Function.comp_def, mul_assoc]

theorem eul_map_mul (γ : Multiset ℂ) (d X : ℂ) : eulerFactorPolynomial (γ.map (· * d)) X = eulerFactorPolynomial γ (d * X) := by
  unfold eulerFactorPolynomial; simp only [Multiset.map_map, Function.comp_def, mul_assoc]

theorem prod_map_mul_const (x : Multiset ℂ) (c : ℂ) : (x.map (· * c)).prod = x.prod * c ^ x.card := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons z x ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, pow_succ]; ring

variable {K : Type} [Field K] [NumberField K]

theorem q_ne (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (v : Pl K) : (q v : ℂ) ≠ 0 := by
  have := (hq1 K).1 v
  exact_mod_cast (show q v ≠ 0 by linarith)

theorem normCpow_ne_zero (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (v : Pl K) (s : ℂ) : qs v s ≠ 0 := by
  unfold qs; rw [Ne, cpow_eq_zero_iff]; exact fun h => q_ne hq1 v h.1

theorem normCpow_add (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (v : Pl K) (s t : ℂ) : qs v (s + t) = qs v s * qs v t := by
  unfold qs; rw [neg_add, cpow_add _ _ (q_ne hq1 v)]

theorem qs_nat_mul_eq_pow (v : Pl K) (n : ℕ) (s : ℂ) : qs v (n * s) = qs v s ^ n := by
  unfold qs; rw [← cpow_nat_mul, mul_neg]

theorem conj_normCpow (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (v : Pl K) (t : ℂ) : conj (qs v t) = qs v (conj t) := by
  unfold qs
  have h2 := (hq1 K).1 v
  have hq : ((q v : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by linarith)]; exact Real.pi_ne_zero.symm
  have := Complex.conj_cpow ((q v : ℝ) : ℂ) (-conj t) hq
  rw [Complex.conj_ofReal, map_neg, Complex.conj_conj] at this
  exact this.symm

theorem conj_normCpow_mul_normCpow_add (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (v : Pl K) (u : ℝ) (s : ℂ) :
    conj (qs v (u * I)) * qs v (s + u * I) = qs v s := by
  have h : qs v (-(u * I)) * qs v (u * I) = 1 := by rw [← normCpow_add hq1]; simp [qs]
  rw [conj_normCpow hq1, show conj ((u : ℂ) * I) = -(u * I) by simp, normCpow_add hq1 v s]
  linear_combination (qs v s) * h
end GeneralLinearForms.Proofs₂.AsaiPolesTheorem
