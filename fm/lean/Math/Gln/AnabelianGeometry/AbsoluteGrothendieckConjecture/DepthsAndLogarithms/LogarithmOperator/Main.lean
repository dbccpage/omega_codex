import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.LogarithmOperator.SuccessiveApproximation
namespace AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
open MvPowerSeries
noncomputable section

variable (p : ℕ) [Fact p.Prime] {h : ℕ}

theorem lo_step (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (μ : MvPowerSeries (Fin h) ℤ_[p]) (hμ : 2 ≤ μ.order)
    (n : ℕ) : ((n + 2 : ℕ) : ℕ∞) ≤ (lo_seq p hM hI μ (n + 1) - lo_seq p hM hI μ n).order := by
  obtain ⟨_, hB⟩ := lo_seq_inv p hM hI μ hμ n
  have hs : lo_seq p hM hI μ (n + 1) = lo_seq p hM hI μ n *
      (1 + C (lo_c p n) * (μ - lo_L p hM hI (lo_seq p hM hI μ n))) := rfl
  rw [hs, mul_add, mul_one, add_sub_cancel_left]
  exact le_trans (le_trans (le_trans (le_trans hB le_add_self) le_order_mul) le_add_self) le_order_mul

theorem lo_close (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (μ : MvPowerSeries (Fin h) ℤ_[p]) (hμ : 2 ≤ μ.order)
    (n m : ℕ) (hnm : n ≤ m) :
    ((n + 2 : ℕ) : ℕ∞) ≤ (lo_seq p hM hI μ m - lo_seq p hM hI μ n).order := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have e : lo_seq p hM hI μ (m + 1) - lo_seq p hM hI μ n =
        (lo_seq p hM hI μ (m + 1) - lo_seq p hM hI μ m) + (lo_seq p hM hI μ m - lo_seq p hM hI μ n) := by
      abel
    rw [e]
    refine le_trans (le_min ?_ ih) min_order_le_add
    exact le_trans (by exact_mod_cast (by omega : n + 2 ≤ m + 2)) (lo_step p hM hI μ hμ m)

def lo_lim (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (μ : MvPowerSeries (Fin h) ℤ_[p]) :
    MvPowerSeries (Fin h) ℤ_[p] := fun d => coeff d (lo_seq p hM hI μ d.degree)

theorem lo_lim_close (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (μ : MvPowerSeries (Fin h) ℤ_[p])
    (hμ : 2 ≤ μ.order) (n : ℕ) :
    ((n + 2 : ℕ) : ℕ∞) ≤ (lo_lim p hM hI μ - lo_seq p hM hI μ n).order := by
  refine le_order fun d hd => ?_
  have hd' : d.degree < n + 2 := by exact_mod_cast hd
  rw [map_sub, sub_eq_zero]
  show coeff d (lo_seq p hM hI μ d.degree) = coeff d (lo_seq p hM hI μ n)
  rcases le_total d.degree n with hle | hle
  · have := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast (by omega : d.degree < d.degree + 2))
      (lo_close p hM hI μ hμ _ _ hle))
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  · have := coeff_of_lt_order (lt_of_lt_of_le hd (lo_close p hM hI μ hμ _ _ hle))
    rw [map_sub, sub_eq_zero] at this
    exact this

theorem frobeniusLogBijective_of_integrality (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) : FrobeniusLogBijective p := by
  intro h
  refine ⟨fun f hf => ?_, fun μ hμ => ?_⟩
  · refine ⟨lo_L p hM hI f, ?_, lo_L_spec p hM hI f hf⟩
    have hU : (1 : ℕ∞) ≤ (f.map (lo_i p) - 1).order := by
      apply one_le_order_iff_constCoeff_eq_zero.mpr
      rw [map_sub, constantCoeff_map, hf, map_one, map_one, sub_self]
    have := lo_M_lead p 1 le_rfl _ (by exact_mod_cast hU)
    rw [pow_one, sub_self, zero_smul, sub_zero, add_sub_cancel, ← lo_L_spec p hM hI f hf,
      lo_ord_smul_iff p (lo_p_ne p), lo_ord_map] at this
    exact le_trans (by norm_num) this
  · set L := lo_lim p hM hI μ
    have hL1 : 2 ≤ (L - 1).order := le_trans (by norm_num) (lo_lim_close p hM hI μ hμ 0)
    have hLc : constantCoeff L = 1 := lo_const_one_of p (k := 2) (by norm_num) (by exact_mod_cast hL1)
    have hLM : (p : ℚ_[p]) • μ.map (lo_i p) = lo_M p (L.map (lo_i p)) := by
      rw [← sub_eq_zero]
      refine MvPowerSeries.ext fun d => ?_
      rw [map_zero]
      obtain ⟨hA, hB⟩ := lo_seq_inv p hM hI μ hμ d.degree
      rw [lo_ord_r p hM hI μ _ hA] at hB
      have h2 := lo_M_close p hM _ L hA (d.degree + 2) (by omega) (lo_lim_close p hM hI μ hμ d.degree)
      have e : (p : ℚ_[p]) • μ.map (lo_i p) - lo_M p (L.map (lo_i p)) =
          ((p : ℚ_[p]) • μ.map (lo_i p) - lo_M p ((lo_seq p hM hI μ d.degree).map (lo_i p))) -
            (lo_M p (L.map (lo_i p)) - lo_M p ((lo_seq p hM hI μ d.degree).map (lo_i p))) := by
        abel
      rw [e]
      exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast (by omega : d.degree < d.degree + 2))
        (lo_ord_sub p hB h2))
    refine ⟨L, ⟨hL1, hLM⟩, fun y hy => ?_⟩
    have hyL : 2 ≤ (y - L).order := by
      have e : y - L = (y - 1) - (L - 1) := by abel
      rw [e]
      exact le_order_sub_padicInt p hy.1 hL1
    exact lo_unique p hM L y hLc hyL (hLM.symm.trans hy.2)

end
end AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
