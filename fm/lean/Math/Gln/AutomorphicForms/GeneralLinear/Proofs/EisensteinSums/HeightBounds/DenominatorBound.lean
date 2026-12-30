import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.SectionBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.DeterminantBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HeightBounds.PolynomialCountingSummable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightCounting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k]

theorem val_pow (hb : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) (hx : x ≠ 0) : ∃ j : ℤ, ‖x‖ = q v ^ (-j) := by
  have h0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-WithZero.log (Valued.v x), ((hb.nrm v x).2.1 _).1 ?_⟩
  rw [neg_neg, WithZero.exp_log h0]

theorem nat_le (hb : AdeleComponentProperties k) (v : Pl k) (N : ℕ) : ‖(N : v.adicCompletion k)‖ ≤ 1 :=
  ((hb.nrm v _).1).2 (natCast_mem _ N)

theorem q_le (hb : AdeleComponentProperties k) (v : Pl k) (h2 : 2 ≤ q v) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k)‖ ≤ (q v)⁻¹ := by
  set x : v.adicCompletion k := ((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k) with hx
  have hq : (1 : ℝ) < q v := by linarith
  by_cases h0 : x = 0
  · rw [h0, norm_zero]; positivity
  have hv : Valued.v x < 1 := by
    have e : x = algebraMap k (v.adicCompletion k) (algebraMap (𝓞 k) k ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k)) := by
      rw [hx, map_natCast, map_natCast]
    have e2 := v.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 k) k ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k))
    rw [e]
    refine lt_of_eq_of_lt e2 ?_
    rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  have hn : ‖x‖ < 1 := by
    by_contra hc
    have h1 : ‖(1 : v.adicCompletion k)‖ ≤ ‖x‖ := by rw [norm_one]; exact not_lt.1 hc
    have := (((hb.nrm v 1).2.2 x).1).1 h1
    rw [map_one] at this
    exact absurd hv (not_lt.2 this)
  obtain ⟨j, hj⟩ := val_pow hb v x h0
  rw [hj] at hn ⊢
  have : -j < 0 := by
    by_contra hc
    exact absurd hn (not_lt.2 (one_le_zpow₀ hq.le (not_lt.1 hc)))
  rw [← _root_.zpow_neg_one]
  exact zpow_le_zpow_right₀ hq.le (by omega)

theorem loc (hb : AdeleComponentProperties k) (v : Pl k) (h2 : 2 ≤ q v) (s : ℝ) (hs : 1 ≤ s) : ∃ m : ℕ, q v ^ m ≤ s ∧
    ∀ x : v.adicCompletion k, ‖x‖ ≤ s → ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k) ^ m * x‖ ≤ 1 := by
  have hq : (1 : ℝ) < q v := by linarith
  have hq0 : (0 : ℝ) < q v := by linarith
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hs hq
  refine ⟨m, hm, fun x hx => ?_⟩
  by_cases h0 : x = 0
  · rw [h0, mul_zero, norm_zero]; exact zero_le_one
  obtain ⟨j, hj⟩ := val_pow hb v x h0
  have h3 : q v ^ (-j) < q v ^ ((m + 1 : ℕ) : ℤ) := by rw [zpow_natCast, ← hj]; exact hx.trans_lt hm'
  have h4 : -j < ((m + 1 : ℕ) : ℤ) := (zpow_lt_zpow_iff_right₀ hq).1 h3
  have h5 : ‖x‖ ≤ q v ^ m := by
    rw [hj, ← zpow_natCast]; exact zpow_le_zpow_right₀ hq.le (by push_cast at h4; omega)
  rw [norm_mul, norm_pow]
  calc _ ≤ ((q v)⁻¹) ^ m * q v ^ m := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (q_le hb v h2) _) h5 (norm_nonneg _) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]

theorem den (hb : AdeleComponentProperties k) (h2 : ∀ v : Pl k, 2 ≤ q v) (s : Pl k → ℝ) (hs : ∀ v, 1 ≤ s v) (hf : (Function.mulSupport s).Finite) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ) ≤ ∏ᶠ v, s v ∧ ∀ x : Ad k, (∀ v, ‖pv v x‖ ≤ s v) → IsIntegralAdele₂ ((N : Ad k) * x) := by
  choose m hm hm' using fun v => loc hb v (h2 v) (s v) (hs v)
  refine ⟨∏ v ∈ hf.toFinset, Ideal.absNorm v.asIdeal ^ m v, ?_, ?_, fun x hx w => ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => ?_
    have := h2 v; rw [q, h] at this; norm_num at this
  · rw [finprod_eq_prod_of_mulSupport_subset s (s := hf.toFinset) (by simp)]
    push_cast
    exact Finset.prod_le_prod₀ (fun v _ => by have := h2 v; rw [q] at this; positivity) fun v _ => hm v
  · rw [map_mul, map_natCast]
    by_cases hw : w ∈ hf.toFinset
    · rw [← Finset.mul_prod_erase _ _ hw, mul_comm (Ideal.absNorm w.asIdeal ^ m w), Nat.cast_mul, mul_assoc, norm_mul]
      push_cast
      refine mul_le_one₀ ?_ (norm_nonneg _) (hm' w _ (hx w))
      have := nat_le hb w (∏ v ∈ hf.toFinset.erase w, Ideal.absNorm v.asIdeal ^ m v)
      push_cast at this; exact this
    · have h1 : s w = 1 := by simpa using hw
      rw [norm_mul]
      exact mul_le_one₀ (nat_le hb w _) (norm_nonneg _) (h1 ▸ hx w)

end GeneralLinearForms.Proofs₂.HeightCounting
