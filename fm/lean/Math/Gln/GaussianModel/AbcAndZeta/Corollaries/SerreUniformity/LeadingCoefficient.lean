import Gln.ForMathlib.Modular.Functions.LocalIntersection
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.HeckeDivisorBounds
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Real Modular LaurentSeries
open scoped MatrixGroups Manifold

namespace SerreUniformityTheory.HeckeRelation.HasHeckeDivisor

variable {p n : ℕ} [Fact p.Prime] {ψ : MatMod p} {P Q : ℍ} {O : ValuationSubring ℂ}
  {F : HeckeRelation n ψ} {f : SL(2, ZMod p) → QSeriesFunction p} (hf : F.HasHeckeDivisor P f)
include hf

theorem mem_modularFunctions {N : ℕ} [NeZero N] (dvd : p ∣ N) (hj : jInvariant P ∈ O)
    (hp : (1 / p : ℂ) ∈ O) : ⇑(f 1) ∈ modularFunctions N O :=
  coe_mem_modularFunctions (regularFunctions_le_weightZeroForms hf.mem)
    (by simpa using hf.series_smul_mem_coeffSubring O.one_mem (by simpa) hp) dvd 1

theorem norm_conj_taylorCoeff_le (hQ : HasNoComplexMultiplication Q) {μ : ℕ}
    (order_eq : orderAt (f 1) Q = μ) (σ : ℂ ≃+* ℂ)
    {l : ℝ} (P_le : log⁺ ‖σ (jInvariant P)‖ ≤ l) (Q_le : log⁺ ‖σ (jInvariant Q)‖ ≤ l) :
    ‖σ (taylorCoeff μ (f 1) Q)‖ ≤ exp (10 ^ 30 * (μ + F.N) * (l + (1 + log p) ^ 2)) := by
  choose f' conj size using hf.exists_isConjugate_norm_le σ
  obtain ⟨Q', hj, le_im⟩ := exists_eq_jInvariant_and_le_im (σ (jInvariant Q))
  obtain ⟨g, hg⟩ : ∃ g, ∀ k, σ (taylorCoeff k (f 1) Q) = taylorCoeff k (f' g) Q' :=
    exists_map_taylorCoeff_eq_of_isConjugate (regularFunctions_le_weightZeroForms hf.mem) conj hj
  have le_order : μ ≤ orderAt (f' g) Q' := by
    by_contra! lt
    lift orderAt (f' g) Q' to ℕ using lt.ne_top with k hk
    rw [← order_eq] at lt
    have coeff_zero : taylorCoeff k (f 1) Q = 0 :=
      (taylorCoeff_eq_zero_iff (f 1).mdifferentiable hQ lt.le).2 lt.ne'
    have conj_zero : taylorCoeff k (f' g) Q' = 0 := by rw [← hg, coeff_zero, map_zero]
    exact (taylorCoeff_eq_zero_iff (f' g).mdifferentiable (hQ.conj hj) hk.le).1 conj_zero hk.symm
  have one_le : 1 ≤ (1 + log p) ^ 2 := one_le_pow₀ (by linarith [log_natCast_nonneg p])
  have l_nonneg := posLog_nonneg.trans P_le
  set R := (1 + log p) ^ 2
  calc ‖σ (taylorCoeff μ (f 1) Q)‖ = ‖taylorCoeff μ (f' g) Q'‖ := by rw [hg]
    _ ≤ exp (l + 58) ^ (μ + F.N) * exp (F.N * (l + 10 ^ 14 * R)) := by
        grw [norm_taylorCoeff_le (f' g).mdifferentiable le_order le_im (size g), ← hj, P_le, Q_le]
    _ ≤ exp ((μ + F.N) * (l + 58 + (l + 10 ^ 14 * R))) := by
        rw [← exp_nat_mul, ← exp_add, mul_add _ (l + 58), Nat.cast_add]
        gcongr
        simp
    _ ≤ _ := by
        rw [mul_comm (10 ^ 30), mul_assoc]
        gcongr
        linarith

end SerreUniformityTheory.HeckeRelation.HasHeckeDivisor
