import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ResidueCardinalityPowers
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.LocalLogarithms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas

variable {k : Type} [Field k] [NumberField k]

def TT (a b : Sys k) : Sys k := fun v => ten (a v) (cj b v)

theorem ps_TT (hp : EulerProductPoles.PowerSumTensorRules) (a b : Sys k) (p : PlaceExponentPair k) : ps 1 (TT a b) p = ps 1 a p * conj (ps 1 b p) := by
  unfold ps TT cj
  rw [hp.powerSumTensor, Multiset.map_map, map_multiset_sum, Multiset.map_map]
  congr 3
  funext z
  simp

theorem ps_add (a b : Sys k) (p : PlaceExponentPair k) : ps 1 (fun v => a v + b v) p = ps 1 a p + ps 1 b p := by
  simp [ps]

theorem ps_tw (b : Sys k) (e : Pl k → ℂ) (p : PlaceExponentPair k) : ps 1 (tw b e) p = e p.1 ^ (p.2 : ℕ) * ps 1 b p := by
  unfold ps tw
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 2
  funext z
  simp [mul_pow, mul_comm]

theorem ps_congr (a b : Sys k) (p : PlaceExponentPair k) (h : a p.1 = b p.1) : ps 1 a p = ps 1 b p := by
  unfold ps; rw [h]

def PrimePowerNegExp (p : PlaceExponentPair k) (s : ℂ) : ℂ := exp (-(Real.log (Qp p) : ℂ) * s)

theorem Qp_cpow_neg_eq_EE (h1 : NumberFieldPlaces.St_q1) (p : PlaceExponentPair k) (s : ℂ) : (Qp p : ℂ) ^ (-s) = PrimePowerNegExp p s := by
  unfold PrimePowerNegExp
  rw [cpow_def_of_ne_zero (by exact_mod_cast (residueCardPow_pos h1 p).ne'), ← ofReal_log (residueCardPow_pos h1 p).le]
  ring_nf

theorem normPower_pow_eq_primePowerNegExp (h1 : NumberFieldPlaces.St_q1) (p : PlaceExponentPair k) (s : ℂ) : qs p.1 s ^ (p.2 : ℕ) = PrimePowerNegExp p s := by
  unfold qs PrimePowerNegExp
  rw [GeneralLinearForms.Proofs₂.EulerProductExponential.cpow_neg_pow_eq_exp (q_pos h1 p.1), log_primePowerNorm]
  push_cast
  ring_nf

theorem primePowerNegExp_add (p : PlaceExponentPair k) (s w : ℂ) : PrimePowerNegExp p (s + w) = PrimePowerNegExp p s * PrimePowerNegExp p w := by
  unfold PrimePowerNegExp; rw [← exp_add]; ring_nf

theorem conj_EE_eq_EE_conj (p : PlaceExponentPair k) (s : ℂ) : conj (PrimePowerNegExp p s) = PrimePowerNegExp p (conj s) := by
  unfold PrimePowerNegExp; rw [← exp_conj]; simp

theorem primePowerNegExp_zero (p : PlaceExponentPair k) : PrimePowerNegExp p 0 = 1 := by simp [PrimePowerNegExp]

theorem norm_primePowerNegExp_eq_re (p : PlaceExponentPair k) (s : ℂ) : ‖PrimePowerNegExp p s‖ = ‖PrimePowerNegExp p (s.re : ℂ)‖ := by
  unfold PrimePowerNegExp; rw [norm_exp, norm_exp]; simp

theorem logSeriesTerm_eq_ite (h1 : NumberFieldPlaces.St_q1) (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) (p : PlaceExponentPair k) :
    ls S γ s p = if p.1 ∈ S then 0 else ps 1 γ p / (p.2 : ℕ) * PrimePowerNegExp p s := by
  unfold ls; rw [Qp_cpow_neg_eq_EE h1]

theorem ls_eq_sum_ls_TT_add_conj (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) (x t : ℝ) (p : PlaceExponentPair k) :
    ls S (TT (fun v => a v + tw b (fun v => qs v (-(t * I))) v) (fun v => a v + tw b (fun v => qs v (-(t * I))) v)) x p =
      ls S (TT a a) x p + ls S (TT b b) x p + ls S (TT a b) (x + t * I) p + conj (ls S (TT a b) (x + t * I) p) := by
  simp only [logSeriesTerm_eq_ite h1]
  split_ifs
  · simp
  · rw [ps_TT hp, ps_TT hp, ps_TT hp, ps_TT hp, ps_add, ps_tw, normPower_pow_eq_primePowerNegExp h1, primePowerNegExp_add]
    have e1 : PrimePowerNegExp p (-(t * I)) * PrimePowerNegExp p (t * I) = 1 := by rw [← primePowerNegExp_add, neg_add_cancel, primePowerNegExp_zero]
    have e2 : conj (PrimePowerNegExp p (-(t * I))) = PrimePowerNegExp p (t * I) := by rw [conj_EE_eq_EE_conj]; simp
    have e3 : conj (PrimePowerNegExp p (t * I)) = PrimePowerNegExp p (-(t * I)) := by rw [conj_EE_eq_EE_conj]; simp
    have e4 : conj (PrimePowerNegExp p (x : ℂ)) = PrimePowerNegExp p (x : ℂ) := by rw [conj_EE_eq_EE_conj]; simp
    simp only [map_add, map_mul, map_div₀, Complex.conj_conj, map_natCast, e2, e3, e4]
    linear_combination (ps 1 b p * conj (ps 1 b p) / (p.2 : ℕ) * PrimePowerNegExp p x) * e1

theorem logSeriesTerm_tensor_shift (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) (u : ℝ)
    (h : ∀ v ∉ S, b v = (a v).map (· * qs v (u * I))) (s : ℂ) (p : PlaceExponentPair k) :
    ls S (TT a b) s p = ls S (TT a a) (s - u * I) p := by
  simp only [logSeriesTerm_eq_ite h1]
  split_ifs with hS
  · rfl
  · rw [ps_TT hp, ps_TT hp, ps_congr b (tw a fun v => qs v (u * I)) p (h _ hS), ps_tw, normPower_pow_eq_primePowerNegExp h1, sub_eq_add_neg, primePowerNegExp_add,
      map_mul, conj_EE_eq_EE_conj]
    simp only [map_mul, conj_ofReal, conj_I, mul_neg]
    ring

theorem norm_logSeriesTerm_tensor_le (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) (s : ℂ) (p : PlaceExponentPair k) :
    ‖ls S (TT a b) s p‖ ≤ ‖ls S (TT a a) (s.re : ℂ) p‖ + ‖ls S (TT b b) (s.re : ℂ) p‖ := by
  simp only [logSeriesTerm_eq_ite h1]
  split_ifs
  · simp
  · rw [ps_TT hp, ps_TT hp, ps_TT hp]
    simp only [norm_mul, norm_div, RCLike.norm_conj, norm_natCast]
    rw [norm_primePowerNegExp_eq_re p s, ← add_mul, ← add_div]
    gcongr
    nlinarith [sq_nonneg (‖ps 1 a p‖ - ‖ps 1 b p‖), norm_nonneg (ps 1 a p), norm_nonneg (ps 1 b p)]

end GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
