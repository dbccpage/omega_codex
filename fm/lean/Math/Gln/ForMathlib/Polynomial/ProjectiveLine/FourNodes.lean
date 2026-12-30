import Gln.ForMathlib.Polynomial.ProjectiveLine.RationalMap
later_mathlib

open Polynomial Finset Function

namespace ParabolicBundle

variable {k ι : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem X_sub_one_pow_dvd_sum {m : ι → ℕ} (injective : Injective m)
    (card_eq : Fintype.card ι = n + 1) :
    (X - C 1) ^ n ∣ ∑ i, C (Lagrange.nodalWeight univ (m · : ι → k) i) * X ^ m i := by
  refine X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j lt => ?_)
  let P := descPochhammer k j
  have low : P.degree < n := degree_le_natDegree.trans_lt (by simpa [P])
  have difference : P.coeff n = ∑ i, P.eval ↑(m i) / ∏ l ∈ univ.erase i, (m i - m l : k) := by
    simpa [card_eq] using Lagrange.coeff_eq_sum (s := univ)
      (Nat.cast_injective.comp injective).injOn
      (low.trans (mod_cast card_eq.ge))
  have binomial (a : ℕ) : ((X + 1 : k[X]) ^ a).coeff j = P.eval ↑a / j.factorial := by
    rw [coeff_X_add_one_pow, Nat.cast_choose_eq_descPochhammer_div]
  calc _ = ∑ i, Lagrange.nodalWeight univ (m · : ι → k) i * (P.eval ↑(m i) / j.factorial) := by
        simp [Polynomial.sum_comp, binomial]
    _ = P.coeff n / j.factorial := by
        simp [difference, Lagrange.nodalWeight, sum_div, inv_mul_eq_div, div_right_comm]
    _ = 0 := by rw [coeff_eq_zero_of_degree_lt low, zero_div]

theorem nodalWeight_neg (j : Fin (n + 1)) :
    letI m : Fin (n + 1) ⊕ Fin (n + 1) → ℕ := Sum.elim (4 * · + 1) (4 * ·)
    Lagrange.nodalWeight univ (m · : _ → ℚ) (.inr j) < 0 := by
  have others : univ.erase (.inr j) = (insert j (univ.erase j)).disjSum (univ.erase j) := by
    simp [Finset.ext_iff]
  have same_sign (l) (mem : l ∈ univ.erase j) :
      0 < (4 * j - (4 * l + 1) : ℚ)⁻¹ * (4 * j - 4 * l : ℚ)⁻¹ := by
    have pos : (0 : ℤ) < (4 * j - (4 * l + 1)) * (4 * j - 4 * l) := mul_pos_iff.2 (by grind)
    qify at pos
    rwa [← mul_inv, inv_pos]
  rw [Lagrange.nodalWeight, others, prod_disjSum, prod_insert (by simp), mul_assoc,
    ← prod_mul_distrib]
  exact mul_neg_of_neg_of_pos (by simp) (prod_pos fun l mem => by simpa using same_sign l mem)

omit [CharZero k] in
theorem RationalMap.exists_div {N D : k[X]} (ne : D ≠ 0) (lt : D.natDegree < N.natDegree) :
    ∃ φ : RationalMap k, φ.degree ≤ N.natDegree ∧
      ∀ (c b : k) (e : ℕ), D.eval c ≠ 0 → (X - C c) ^ e ∣ N - b • D → e ≤ φ.multiplicity c b := by
  classical
  obtain ⟨P, Q, N_eq, D_eq, unit⟩ := extract_gcd N D
  generalize gcd N D = G at N_eq D_eq
  subst N_eq D_eq
  obtain ⟨G_ne, Q_ne⟩ := mul_ne_zero_iff.1 ne
  have N_degree := natDegree_mul G_ne (right_ne_zero_of_mul (ne_zero_of_natDegree_gt lt))
  have D_degree := natDegree_mul G_ne Q_ne
  obtain ⟨φ, degree_eq, -, finite⟩ :=
    exists_of_isCoprime ((gcd_isUnit_iff ..).1 unit) one_pos (by lia)
  refine ⟨φ, by lia, fun c b e off dvd => (finite ..).2 ?_⟩
  have apart : IsCoprime (X - C c) G := (irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun common =>
    off (dvd_iff_isRoot.1 (common.mul_right Q))
  exact apart.pow_left.dvd_of_dvd_mul_left (by rwa [mul_sub, mul_smul_comm])

variable (k n) in
theorem RationalMap.exists_fixes_fourthRoots : ∃ φ : RationalMap k, φ.degree ≤ 4 * n + 1 ∧
    (∀ ε : k, ε ^ 4 = 1 → (2 * n + 1 : ℕ) ≤ φ.multiplicity ε ε) ∧ φ (0 : k) = (0 : k) := by
  let m : Fin (n + 1) ⊕ Fin (n + 1) → ℕ := Sum.elim (4 * · + 1) (4 * ·)
  have injective : Injective m := by
    rintro (i | i) (j | j) <;> simp [m, Fin.ext_iff] <;> omega
  let w := Lagrange.nodalWeight univ (m · : _ → k)
  have ne (i) : w i ≠ 0 :=
    Lagrange.nodalWeight_ne_zero (Nat.cast_injective.comp injective).injOn (mem_univ i)
  let N : k[X] := ∑ j, C (w (.inl j)) * X ^ m (.inl j)
  let D : k[X] := ∑ j, C (-w (.inr j)) * X ^ m (.inr j)
  have at_one : (X - C 1) ^ (2 * n + 1) ∣ N - D := by
    simpa [N, D] using X_sub_one_pow_dvd_sum (k := k) injective (by simp +arith)
  have D_le : D.natDegree ≤ 4 * n := natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le ..).trans (by simp [m, j.is_le])
  have N_eq : N.natDegree = 4 * n + 1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le ..).trans (by simp [m, j.is_le])) ?_
    simpa [N, show 4 * n + 1 = m (.inl (.last n)) from rfl, injective.eq_iff] using ne _
  have at_zero : D.eval 0 ≠ 0 := by simpa [D, m, eval_finsetSum, Fin.sum_univ_succ] using ne _
  obtain ⟨φ, degree_le, orders⟩ :=
    exists_div (N := N) (D := D) (fun zero => at_zero (by simp [zero])) (by lia)
  refine ⟨φ, by lia, fun ε root => orders _ _ _ ?off ?order,
    apply_eq_of_le_multiplicity one_ne_zero (orders _ _ _ at_zero (by simp [X_dvd_iff, N, m]))⟩
  case off =>
    have neg : ∑ j, Lagrange.nodalWeight univ (m · : _ → ℚ) (.inr j) < 0 :=
      sum_neg (fun j _ => nodalWeight_neg j) univ_nonempty
    simpa [D, m, w, eval_finsetSum, pow_mul, root, Lagrange.nodalWeight, ← Rat.cast_inj (α := k)]
      using neg.ne
  obtain ⟨η, η_root, inverse⟩ : ∃ η : k[X], η ^ 4 = 1 ∧ C ε * η = 1 :=
    ⟨C (ε ^ 3), by rw [← C_pow, pow_right_comm, root, one_pow, C_1],
      by rw [← C_mul, ← pow_succ', root, C_1]⟩
  have N_turns : N.comp (η * X) = η * N := by
    simp [N, m, Polynomial.sum_comp, mul_pow, pow_succ' η (4 * _), pow_mul η, η_root, mul_sum,
      mul_left_comm η]
  have D_stays : D.comp (η * X) = D := by
    simp [D, m, Polynomial.sum_comp, mul_pow, pow_mul η, η_root]
  calc (X - C ε) ^ (2 * n + 1) ∣ (η * X - 1) ^ (2 * n + 1) := pow_dvd_pow_of_dvd ⟨η, by grind⟩ _
    _ ∣ (N - D).comp (η * X) := by simpa using _root_.map_dvd (compRingHom (η * X)) at_one
    _ = η * N - D := by rw [sub_comp, N_turns, D_stays]
    _ ∣ C ε * (η * N - D) := dvd_mul_left ..
    _ = N - ε • D := by rw [smul_eq_C_mul, mul_sub, ← mul_assoc, inverse, one_mul]

end ParabolicBundle
