import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalZetaIntegral.CompleteHomogeneousRecursion

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSeriesSymmetric
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Proofs₂.JacobiTrudiLemmas

def SignedEsymmSeries (m : Multiset ℂ) : PowerSeries ℂ := PowerSeries.mk fun i => (-1 : ℂ) ^ i * m.esymm i

theorem esymm_cons (x : ℂ) (m : Multiset ℂ) (i : ℕ) :
    (x ::ₘ m).esymm (i + 1) = m.esymm (i + 1) + x * m.esymm i := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem Es_cons_eq_mul (x : ℂ) (m : Multiset ℂ) : SignedEsymmSeries (x ::ₘ m) = (1 - PowerSeries.C x * PowerSeries.X) * SignedEsymmSeries m := by
  ext i
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases i with
  | zero => simp [SignedEsymmSeries, esymm0]
  | succ i =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [SignedEsymmSeries, PowerSeries.coeff_mk, esymm_cons]
    ring

theorem esymm_big (b : Multiset ℂ) {i : ℕ} (h : b.card < i) : b.esymm i = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty i h]

theorem prod_one_sub_C_mul_X_eq_Es (b : Multiset ℂ) : (b.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod = SignedEsymmSeries b := by
  induction b using Multiset.induction_on with
  | empty =>
    ext i
    cases i with
    | zero => simp [SignedEsymmSeries, esymm0]
    | succ i => simp [SignedEsymmSeries, esymm_big (0 : Multiset ℂ) (i := i + 1) (by simp)]
  | cons x m ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Es_cons_eq_mul]

theorem main : CompleteHomogeneousGeneratingSeries := by
  intro b
  unfold IsInverseEulerSeries
  rw [prod_one_sub_C_mul_X_eq_Es, mul_comm]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [SignedEsymmSeries, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [esymm0, hZ_zero_eq_one]
  | succ j =>
    have hr := sum_neg_one_pow_mul_esymm_mul_hZ_eq_zero b (n := ((j + 1 : ℕ) : ℤ)) (by positivity)
    have e1 : ∑ k ∈ Finset.range (j + 1).succ, (-1 : ℂ) ^ k * b.esymm k * SphericalZetaIntegral.hZ b (((j + 1 - k : ℕ)) : ℤ)
        = ∑ k ∈ Finset.range (j + 1 + 1 + (b.card + 1)), (-1 : ℂ) ^ k * b.esymm k * SphericalZetaIntegral.hZ b (((j + 1 : ℕ) : ℤ) - (k : ℤ)) := by
      rw [Finset.sum_range_add]
      have z : ∑ x ∈ Finset.range (b.card + 1), (-1 : ℂ) ^ (j + 1 + 1 + x) * b.esymm (j + 1 + 1 + x) *
          SphericalZetaIntegral.hZ b (((j + 1 : ℕ) : ℤ) - ((j + 1 + 1 + x : ℕ) : ℤ)) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [hZ_eq_zero_of_neg b (by push_cast; omega), mul_zero])
      rw [z, add_zero]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ j + 1 := by have := Finset.mem_range.1 hk; omega
      rw [Nat.cast_sub hk']
    have e2 : ∑ k ∈ Finset.range (j + 1 + 1 + (b.card + 1)), (-1 : ℂ) ^ k * b.esymm k * SphericalZetaIntegral.hZ b (((j + 1 : ℕ) : ℤ) - (k : ℤ))
        = ∑ k ∈ Finset.range (b.card + 1), (-1 : ℂ) ^ k * b.esymm k * SphericalZetaIntegral.hZ b (((j + 1 : ℕ) : ℤ) - (k : ℤ)) := by
      rw [add_comm (j + 1 + 1), Finset.sum_range_add]
      have z : ∑ x ∈ Finset.range (j + 1 + 1), (-1 : ℂ) ^ (b.card + 1 + x) * b.esymm (b.card + 1 + x) *
          SphericalZetaIntegral.hZ b (((j + 1 : ℕ) : ℤ) - ((b.card + 1 + x : ℕ) : ℤ)) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [esymm_big b (by omega), mul_zero, zero_mul])
      rw [z, add_zero]
    rw [e1, e2, hr]
    simp

end GeneralLinearForms.Proofs₂.HeckeSeriesSymmetric
