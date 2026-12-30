import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedInductionDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnitarityCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.MackeyEulerFactors
open NumberField Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem norm_prod_nthRoots {m : ℕ} (m0 : 0 < m) (b : ℂ) : ‖(nthRoots m b).prod‖ = ‖b‖ := by
  have e := (IsAlgClosed.splits (X ^ m - C b)).coeff_zero_eq_prod_roots_of_monic (monic_X_pow_sub_C b m0.ne')
  have c : (X ^ m - C b : ℂ[X]).coeff 0 = -b := by simp [coeff_X_pow, m0.ne]
  rw [c] at e
  have := congrArg (fun z : ℂ => ‖z‖) e
  simp only [norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul] at this
  exact this.symm
theorem norm_prod_bind_nthRoots {m : ℕ} (m0 : 0 < m) (t : Multiset ℂ) : ‖(t.bind (nthRoots m)).prod‖ = ‖t.prod‖ := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.cons_bind, Multiset.prod_add, Multiset.prod_cons, norm_mul, norm_mul, ih, norm_prod_nthRoots m0]
theorem norm_prod_sum_bind_nthRoots_eq_one {ι : Type} (V : Finset ι) (t : ι → Multiset ℂ) (m : ι → ℕ) (m0 : ∀ w ∈ V, 0 < m w)
    (h1 : ∀ w ∈ V, ‖(t w).prod‖ = 1) : ‖(∑ w ∈ V, (t w).bind (nthRoots (m w))).prod‖ = 1 := by
  rw [Multiset.prod_sum, norm_prod]
  exact Finset.prod_eq_one fun w hw => (norm_prod_bind_nthRoots (m0 w hw) _).trans (h1 w hw)
theorem eq_sum_bind_nthRoots_of_eulerPolynomial_eq {ι : Type} (V : Finset ι) (t : ι → Multiset ℂ) (m : ι → ℕ) (m0 : ∀ w ∈ V, 0 < m w)
    (ht : ∀ w ∈ V, ∀ a ∈ t w, a ≠ 0) (s : Multiset ℂ) (hs : ∀ a ∈ s, a ≠ 0)
    (e : eulerPolynomial₂ s = ∏ w ∈ V, expand ℂ (m w) (eulerPolynomial₂ (t w))) : s = ∑ w ∈ V, (t w).bind (nthRoots (m w)) := by
  refine BaseChangeAndInduction.eq_of_eulerPoly_eq hs (fun a ha => ?_) ?_
  · obtain ⟨w, hw, h⟩ := Multiset.mem_sum.1 ha
    obtain ⟨b, hb, h'⟩ := Multiset.mem_bind.1 h
    exact TotallyRealFunctoriality.x2.nth_ne (m0 w hw) (ht w hw b hb) h'
  · rw [e, LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum]
    exact Finset.prod_congr rfl fun w hw => (BaseChangeAndInduction.eulerPoly_bind_nthRoots (m0 w hw) _).symm
theorem pw_nthRoots {m : ℕ} (m0 : 0 < m) {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    pw (nthRoots m a) n = if m ∣ n then m * a ^ (n / m) else 0 := by
  obtain ⟨t, rfl, ts⟩ := TotallyRealFunctoriality.x2.nth_eq a ha m0
  have e := ts (-(n : ℤ))
  simp only [neg_neg, zpow_natCast] at e
  rw [pw, e]
  have dv : (m : ℤ) ∣ -(n : ℤ) ↔ m ∣ n := by rw [Int.dvd_neg, Int.natCast_dvd_natCast]
  by_cases hd : m ∣ n
  · rw [if_pos (dv.2 hd), if_pos hd]
    obtain ⟨c, rfl⟩ := hd
    have m0' : (m : ℤ) ≠ 0 := by exact_mod_cast m0.ne'
    have q : -(-((m * c : ℕ) : ℤ) / (m : ℤ)) = (c : ℤ) := by
      have : -((m * c : ℕ) : ℤ) = (m : ℤ) * (-(c : ℤ)) := by push_cast; ring
      rw [this, Int.mul_ediv_cancel_left _ m0']; ring
    rw [q, zpow_natCast, Nat.mul_div_cancel_left _ m0]
  · rw [if_neg (fun h => hd (dv.1 h)), if_neg hd, mul_zero]
theorem pw_bind_nthRoots {m : ℕ} (m0 : 0 < m) (t : Multiset ℂ) (ht : ∀ a ∈ t, a ≠ 0) (n : ℕ) :
    pw (t.bind (nthRoots m)) n = if m ∣ n then m * pw t (n / m) else 0 := by
  induction t using Multiset.induction_on with
  | empty => simp [pw]
  | cons a t ih =>
    rw [Multiset.cons_bind, powerSum_add₃, ih fun b hb => ht b (Multiset.mem_cons_of_mem hb),
      pw_nthRoots m0 (ht a (Multiset.mem_cons_self a t)), powerSum_cons₂]
    split_ifs <;> ring
theorem pw_sum_bind_nthRoots {ι : Type} (V : Finset ι) (t : ι → Multiset ℂ) (m : ι → ℕ) (m0 : ∀ w ∈ V, 0 < m w)
    (ht : ∀ w ∈ V, ∀ a ∈ t w, a ≠ 0) (n : ℕ) :
    pw (∑ w ∈ V, (t w).bind (nthRoots (m w))) n =
      ∑ w ∈ V.filter fun w => m w ∣ n, (m w : ℂ) * pw (t w) (n / m w) := by
  rw [Finset.sum_filter]
  induction V using Finset.induction_on with
  | empty => simp [pw]
  | insert i V hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, powerSum_add₃, ih (fun w hw => m0 w (Finset.mem_insert_of_mem hw))
      (fun w hw => ht w (Finset.mem_insert_of_mem hw)), pw_bind_nthRoots (m0 i (Finset.mem_insert_self i V))
      _ (ht i (Finset.mem_insert_self i V))]
theorem induced_power_sum_bound {ι : Type} (V : Finset ι) (t : ι → Multiset ℂ) (m : ι → ℕ) (m0 : ∀ w ∈ V, 0 < m w)
    (ht : ∀ w ∈ V, ∀ a ∈ t w, a ≠ 0) (r : ℕ) (hr : ∑ w ∈ V, m w = r) (n : ℕ) :
    ‖pw (∑ w ∈ V, (t w).bind (nthRoots (m w))) n‖ ^ 2 ≤
      (r : ℝ) ^ 3 * ∑ w ∈ V.filter (fun w => m w ∣ n), ‖pw (t w) (n / m w)‖ ^ 2 := by
  rw [pw_sum_bind_nthRoots V t m m0 ht]
  set W := V.filter fun w => m w ∣ n with hW
  have hm : ∀ w ∈ W, m w ≤ r := fun w hw => by
    rw [← hr]; exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.1 hw).1
  have hc : W.card ≤ r := by
    calc W.card ≤ V.card := Finset.card_filter_le _ _
      _ = ∑ _w ∈ V, 1 := by simp
      _ ≤ ∑ w ∈ V, m w := Finset.sum_le_sum fun w hw => m0 w hw
      _ = r := hr
  have h1 : ‖∑ w ∈ W, (m w : ℂ) * pw (t w) (n / m w)‖ ≤ ∑ w ∈ W, (r : ℝ) * ‖pw (t w) (n / m w)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm w hw) (norm_nonneg _)
  calc ‖∑ w ∈ W, (m w : ℂ) * pw (t w) (n / m w)‖ ^ 2
      ≤ (∑ w ∈ W, (r : ℝ) * ‖pw (t w) (n / m w)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ W.card * ∑ w ∈ W, ((r : ℝ) * ‖pw (t w) (n / m w)‖) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = W.card * ((r : ℝ) ^ 2 * ∑ w ∈ W, ‖pw (t w) (n / m w)‖ ^ 2) := by
        simp only [mul_pow, ← Finset.mul_sum]
    _ ≤ (r : ℝ) * ((r : ℝ) ^ 2 * ∑ w ∈ W, ‖pw (t w) (n / m w)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = (r : ℝ) ^ 3 * ∑ w ∈ W, ‖pw (t w) (n / m w)‖ ^ 2 := by ring
end CMBaseChange
