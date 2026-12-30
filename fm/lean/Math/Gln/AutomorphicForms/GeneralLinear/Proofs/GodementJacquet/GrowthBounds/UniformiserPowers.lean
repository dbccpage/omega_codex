import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SimpleRootNorms
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem dec (hB : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hq : 1 < q v) (x : (v.adicCompletion k)ˣ) :
    ∃ (m : ℤ) (e : (v.adicCompletion k)ˣ), ‖e.val‖ = 1 ∧ x = ϖ ^ m * e := by
  have hv0 : Valued.v x.val ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  set m : ℤ := -WithZero.log (Valued.v x.val) with hm
  have hx : ‖x.val‖ = q v ^ (-m) := ((hB.nrm v x.val).2.1 m).1 (by rw [hm, neg_neg, WithZero.exp_log hv0])
  have hp : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((hB.nrm v ϖ.val).2.1 1).1 hϖ
  have hq0 : q v ≠ 0 := by linarith
  refine ⟨m, ϖ ^ (-m) * x, ?_, by rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]⟩
  rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, hp, hx, ← zpow_mul, ← zpow_add₀ hq0]
  have : (-1 : ℤ) * -m + -m = 0 := by ring
  rw [this, zpow_zero]

theorem norm_uniformiser_zpow_mul (hB : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (m : ℤ) (e : (v.adicCompletion k)ˣ)
    (he : ‖e.val‖ = 1) : ‖(ϖ ^ m * e).val‖ = q v ^ (-m) := by
  have hp : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((hB.nrm v ϖ.val).2.1 1).1 hϖ
  rw [Units.val_mul, norm_mul, he, mul_one, Units.val_zpow_eq_zpow_val, norm_zpow, hp, ← zpow_mul, neg_one_mul]

theorem max_zpow_neg_inv_eq_pow_natAbs {a : ℝ} (ha : 1 ≤ a) (l : ℤ) : max (a ^ (-l)) (a ^ (-l))⁻¹ = a ^ l.natAbs := by
  have h1 : ∀ N : ℕ, (a ^ N)⁻¹ ≤ a ^ N := fun N =>
    (inv_le_one_of_one_le₀ (one_le_pow₀ ha)).trans (one_le_pow₀ ha)
  rcases Int.natAbs_eq l with h | h
  · rw [h, Int.natAbs_natCast, zpow_neg, zpow_natCast, inv_inv]; exact max_eq_right (h1 _)
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, neg_neg, zpow_natCast]; exact max_eq_left (h1 _)

theorem torusHeight_eq_pow_sum_natAbs {n : ℕ} {a : ℝ} (ha : 1 ≤ a) (t : Fin n → (v.adicCompletion k)ˣ) (l : Fin n → ℤ)
    (ht : ∀ j, ‖(t j).val‖ = a ^ (-l j)) : hgt t = a ^ (∑ j, (l j).natAbs) := by
  unfold hgt
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ht j, max_zpow_neg_inv_eq_pow_natAbs ha]

theorem rho_le {n : ℕ} (l : Fin n → ℤ) : -twoRhoPairing l ≤ 2 * ((n * ∑ j, (l j).natAbs : ℕ) : ℤ) := by
  unfold twoRhoPairing
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := i.isLt
  have h0 : (0 : ℤ) ≤ i.val := Int.natCast_nonneg _
  have h2 : (i.val : ℤ) + 1 ≤ n := by exact_mod_cast hi
  rcases abs_cases (l i) with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [h] <;> nlinarith

theorem sq_le {a : ℝ} (ha : 1 ≤ a) (m : ℤ) (N : ℕ) (h : m ≤ 2 * (N : ℤ)) : √a ^ m ≤ a ^ N := by
  have hs : 1 ≤ √a := Real.one_le_sqrt.2 ha
  calc √a ^ m ≤ √a ^ (2 * (N : ℤ)) := zpow_le_zpow_right₀ hs h
    _ = a ^ N := by rw [zpow_mul, zpow_ofNat, Real.sq_sqrt (by linarith), zpow_natCast]

theorem norm_simpleRoot_eq_zpow {n : ℕ} {a : ℝ} (ha : 0 < a) (t : Fin n → (v.adicCompletion k)ˣ) (l : Fin n → ℤ)
    (ht : ∀ j, ‖(t j).val‖ = a ^ (-l j)) (i : Fin n) (hi : i.val + 1 < n) :
    ‖(rt t i).val‖ = a ^ (l ⟨i.val + 1, hi⟩ - l i) := by
  unfold rt
  rw [dif_pos hi, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ht, ht, ← zpow_neg, neg_neg,
    ← zpow_add₀ ha.ne']
  congr 1; ring

end GeneralLinearForms.GodementJacquet.SimpleRootNorms
