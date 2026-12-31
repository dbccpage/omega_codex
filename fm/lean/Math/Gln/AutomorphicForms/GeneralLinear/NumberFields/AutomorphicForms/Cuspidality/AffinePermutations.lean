import Mathlib
open Polynomial Finset
noncomputable section
namespace GeneralLinearForms.Cuspidal.BurnsideSubalgebraEqTop

theorem sum_eval {F : Type} [Field F] (U : Finset F) {r : ℕ} (hr : 0 < r) (h : ∀ k, 0 < k → k < r → ∑ u ∈ U, u ^ k = 0)
    (R : F[X]) (hR : R.natDegree ≤ r) : ∑ u ∈ U, (R.eval u - R.coeff 0) = R.coeff r * ∑ u ∈ U, u ^ r := by
  obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have : ∀ u, R.eval u - R.coeff 0 = ∑ k ∈ range (r + 1), R.coeff (k + 1) * u ^ (k + 1) := fun u => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hR), sum_range_succ']; simp
  simp_rw [this]
  rw [sum_comm, sum_range_succ, sum_eq_zero, zero_add, mul_sum]
  intro k hk
  rw [← mul_sum, h _ (by omega) (by simpa using hk), mul_zero]

def dif {F : Type} [Field F] (U : Finset F) (P : F[X]) : F[X] := ∑ u ∈ U, (taylor u P - P)

theorem dif_coeff {F : Type} [Field F] (U : Finset F) {r : ℕ} (hr : 0 < r) (h : ∀ k, 0 < k → k < r → ∑ u ∈ U, u ^ k = 0)
    (P : F[X]) (m : ℕ) (hm : P.natDegree ≤ m + r) : (dif U P).coeff m = (r + m).choose m * P.coeff (r + m) * ∑ u ∈ U, u ^ r := by
  rw [← hasseDeriv_coeff, ← sum_eval U hr h _ ((natDegree_hasseDeriv_le _ _).trans (by omega)), dif, finsetSum_coeff]
  simp [taylor_coeff, hasseDeriv_coeff]

theorem dif_eval {F : Type} [Field F] (U : Finset F) (P : F[X]) (x : F) : (dif U P).eval x = ∑ u ∈ U, (P.eval (x + u) - P.eval x) := by
  simp [dif, eval_finsetSum, taylor_eval]

variable {p : ℕ} [hp : Fact p.Prime]

theorem least (U : Finset (ZMod p)) (h0 : 0 ∉ U) (hn : U.Nonempty) (hc : U.card < p) :
    ∃ r, 0 < r ∧ r ≤ U.card ∧ ∑ u ∈ U, u ^ r ≠ 0 ∧ ∀ k, 0 < k → k < r → ∑ u ∈ U, u ^ k = 0 := by
  classical
  have ex : ∃ r, 0 < r ∧ r ≤ U.card ∧ ∑ u ∈ U, u ^ r ≠ 0 := by
    by_contra hx
    push Not at hx
    have hp0 := hn.card_pos
    have := sum_eval U hp0 (fun k a b => hx k a b.le) (∏ u ∈ U, (X - C u)) (by rw [natDegree_prod_of_monic _ _ fun u _ => monic_X_sub_C u]; simp)
    rw [hx _ hp0 le_rfl, mul_zero, sum_congr rfl (g := fun _ => - ∏ u ∈ U, (-u))] at this
    · rw [sum_const, nsmul_eq_mul, mul_eq_zero, neg_eq_zero, prod_eq_zero_iff, ZMod.natCast_eq_zero_iff] at this
      rcases this with a | ⟨u, a, b⟩
      · exact absurd (Nat.le_of_dvd hp0 a) (by omega)
      · exact h0 (neg_eq_zero.1 b ▸ a)
    · intro u hu
      rw [coeff_zero_eq_eval_zero, eval_prod, eval_prod, prod_eq_zero hu (by simp)]
      simp
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2.1, (Nat.find_spec ex).2.2, fun k a b => ?_⟩
  by_contra hk
  exact Nat.find_min ex b ⟨a, b.le.trans (Nat.find_spec ex).2.1, hk⟩

theorem affine_small (U : Finset (ZMod p)) (h0 : 0 ∉ U) (hn : U.Nonempty) (hc : 2 * U.card < p) (s : ZMod p ≃ ZMod p)
    (hs : ∀ x y, y - x ∈ U ↔ s y - s x ∈ U) : ∃ a b, ∀ x, s x = a * x + b := by
  classical
  obtain ⟨r, r0, rU, rS, rm⟩ := least U h0 hn (by omega)
  obtain ⟨f, fd, fe⟩ : ∃ f : (ZMod p)[X], f.natDegree < p ∧ ∀ x, f.eval x = s x := by
    refine ⟨Lagrange.interpolate univ id s, ?_, fun x => Lagrange.eval_interpolate_at_node (v := id) s (Set.injOn_id _) (mem_univ x)⟩
    have := Lagrange.degree_interpolate_lt (s := univ) (v := id) s (Set.injOn_id _)
    rw [card_univ, ZMod.card] at this
    by_cases h : Lagrange.interpolate univ id s = 0
    · rw [h]; simpa using hp.out.pos
    · exact (natDegree_lt_iff_degree_lt h).2 this
  by_cases hd : f.natDegree ≤ 1
  · exact ⟨f.coeff 1, f.coeff 0, fun x => by rw [← fe, eval_eq_sum_range' (Nat.lt_succ_of_le hd)]; simp [sum_range_succ, add_comm]⟩
  exfalso
  set n := f.natDegree with hn'
  obtain ⟨w, w1, w2⟩ : ∃ w, w * n < p ∧ p ≤ 2 * (w * n) := by
    refine ⟨(p - 1) / n, lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega), ?_⟩
    have a := Nat.div_add_mod' (p - 1) n
    have b := Nat.mod_lt (p - 1) (show 0 < n by omega)
    have c : 1 * n ≤ (p - 1) / n * n := Nat.mul_le_mul_right _ (Nat.div_pos (by omega) (by omega))
    omega
  have dw : (f ^ w).natDegree = w * n := natDegree_pow _ _
  have low : ∀ P : (ZMod p)[X], (dif U P).natDegree ≤ P.natDegree - r := fun P => by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [dif_coeff U r0 rm P m (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have d2 : ((dif U (X ^ w)).comp f).natDegree < w * n - r := by
    have a := low (X ^ w)
    rw [natDegree_X_pow] at a
    refine lt_of_le_of_lt natDegree_comp_le (lt_of_le_of_lt (Nat.mul_le_mul_right _ a) ?_)
    rw [Nat.sub_mul, ← hn']
    have : r * 2 ≤ r * n := Nat.mul_le_mul_left _ (by omega)
    omega
  have e : dif U (f ^ w) = (dif U (X ^ w)).comp f := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := id) Function.injective_id (fun x => ?_) ?_
    · rw [eval_comp, dif_eval, dif_eval]
      simp only [id, eval_pow, eval_X, fe]
      refine sum_equiv (((Equiv.addLeft x).trans s).trans (Equiv.subRight (s x))) (fun u => ?_) fun u _ => by simp
      simpa using hs x (x + u)
    · have := low (f ^ w)
      rw [ZMod.card]; omega
  have := coeff_eq_zero_of_natDegree_lt d2
  rw [← e, dif_coeff U r0 rm _ _ (by omega), show r + (w * n - r) = w * n by omega, mul_eq_zero, mul_eq_zero, ZMod.natCast_eq_zero_iff] at this
  rcases this with (a | a) | a
  · exact absurd ((hp.out.dvd_factorial).1 (a.trans (Dvd.intro _ (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (Nat.sub_le _ _))))) (by omega)
  · rw [← dw, coeff_natDegree, leadingCoeff_eq_zero] at a
    rw [a, natDegree_zero] at dw; omega
  · exact rS a

theorem affine (U : Finset (ZMod p)) (h0 : 0 ∉ U) (hn : U.Nonempty) (hc : ∃ u, u ≠ 0 ∧ u ∉ U) (s : ZMod p ≃ ZMod p)
    (hs : ∀ x y, y - x ∈ U ↔ s y - s x ∈ U) : ∃ a b, ∀ x, s x = a * x + b := by
  classical
  by_cases h : 2 * U.card < p
  · exact affine_small U h0 hn h s hs
  obtain ⟨u, u0, uU⟩ := hc
  refine affine_small (insert 0 U)ᶜ (by simp) ⟨u, by simp [u0, uU]⟩ ?_ s fun x y => by simp [sub_eq_zero, hs x y]
  rw [card_compl, card_insert_of_notMem h0, ZMod.card]
  have := hp.out.pos
  omega
end GeneralLinearForms.Cuspidal.BurnsideSubalgebraEqTop
