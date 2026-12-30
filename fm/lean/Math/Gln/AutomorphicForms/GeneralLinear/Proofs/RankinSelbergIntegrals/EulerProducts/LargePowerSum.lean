import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogarithmPowerSums
open GeneralLinearForms.SatakeSystemBackground

theorem newton0 (a : Multiset ℂ) (m : ℕ) : (m : ℂ) * a.esymm m = (-1) ^ (m + 1) *
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m with x.1 < m, (-1) ^ x.1 * a.esymm x.1 * (a.map (· ^ x.2)).sum := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep a
  have hl : ((Finset.univ : Finset (Fin l.length)).val.map l.get : Multiset ℂ) = Quot.mk _ l := by
    rw [Fin.univ_val_map, List.ofFn_get]; rfl
  have h := congrArg (MvPolynomial.aeval l.get) (MvPolynomial.mul_esymm_eq_sum (Fin l.length) ℂ m)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, MvPolynomial.aeval_esymm_eq_multiset_esymm, hl] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [MvPolynomial.psum, map_sum, ← hl, Multiset.map_map]
  simp only [map_pow, MvPolynomial.aeval_X]
  rfl

theorem newton (a : Multiset ℂ) (m : ℕ) : (m : ℂ) * a.esymm m = (-1) ^ (m + 1) *
    ∑ i ∈ Finset.range m, (-1) ^ i * a.esymm i * (a.map (· ^ (m - i))).sum := by
  rw [newton0, Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [lt_self_iff_false, if_false, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos (Finset.mem_range.1 hi)]

theorem big (a : Multiset ℂ) (n : ℕ) (hn : 0 < n) (hc : a.card = n) (hp : ‖a.prod‖ = 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ 1 ≤ ‖(a.map (· ^ j)).sum‖ := by
  by_contra hcon
  push Not at hcon
  have cl : ∀ m, m ≤ n → ‖a.esymm m‖ ≤ 1 ∧ (0 < m → ‖a.esymm m‖ < 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · simp [Multiset.esymm]
      · have h1 : (m : ℝ) * ‖a.esymm m‖ < m := by
          have e : (m : ℝ) * ‖a.esymm m‖ = ‖(m : ℂ) * a.esymm m‖ := by simp
          rw [e, newton, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine lt_of_le_of_lt (norm_sum_le _ _) ?_
          have : ∑ i ∈ Finset.range m, ‖(-1) ^ i * a.esymm i * (a.map (· ^ (m - i))).sum‖ < ∑ i ∈ Finset.range m, (1 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 h0⟩ fun i hi => ?_
            have hi' := Finset.mem_range.1 hi
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            exact mul_lt_one_of_nonneg_of_lt_one_right (ih i hi' (by omega)).1 (norm_nonneg _) (hcon (m - i) (by omega) (by omega))
          simpa using this
        have h2 : ‖a.esymm m‖ < 1 := by
          have hm0 : (0 : ℝ) < m := by exact_mod_cast h0
          nlinarith
        exact ⟨h2.le, fun _ => h2⟩
  have := (cl n le_rfl).2 hn
  rw [← hc, Multiset.esymm, Multiset.powersetCard_self] at this
  simp [hp] at this

end GeneralLinearForms.Proofs₂.LogarithmPowerSums
