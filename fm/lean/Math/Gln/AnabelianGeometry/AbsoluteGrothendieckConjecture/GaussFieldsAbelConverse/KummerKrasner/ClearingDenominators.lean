import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.SimpleExtensionClosed

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_eq_ev_div_ev (S : gaussFieldSetting p CC) {b : CC}
    (hb : b ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y)) :
    ∃ P Q : MvPolynomial (Fin S.g) S.C', ev S Q ≠ 0 ∧ b = ev S P / ev S Q := by
  have hle : Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) ≤ (ev S).range := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨z, hz⟩, by simp [ev]⟩
    · exact ⟨MvPolynomial.X i, by simp [ev]⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.1 hb
  obtain ⟨P, rfl⟩ := hle hu
  obtain ⟨Q, rfl⟩ := hle hv
  by_cases hQ : ev S Q = 0
  · exact ⟨0, 1, by simp, by simp [hQ]⟩
  · exact ⟨P, Q, hQ, rfl⟩

theorem exists_monic_eval_mul_eq_zero (S : gaussFieldSetting p CC) (n : ℕ) (b : ℕ → CC)
    (hb : ∀ i, b i ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y)) (x1 : CC)
    (hx1 : x1 ^ n + ∑ i ∈ Finset.range n, b i * x1 ^ i = 0) :
    ∃ (d : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C')), d ∈ S.FF0 ∧ d ≠ 0 ∧ F.Monic ∧
      F.natDegree = n ∧ F.eval₂ (ev S) (d * x1) = 0 := by
  classical
  choose P Q hQ hPQ using fun i => exists_eq_ev_div_ev S (hb i)
  set D := ∏ i ∈ Finset.range n, Q i with hD
  have hd0 : ev S D ≠ 0 := by
    rw [hD, map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hQ i
  let c : ℕ → MvPolynomial (Fin S.g) S.C' := fun i =>
    P i * (∏ j ∈ (Finset.range n).erase i, Q j) * D ^ (n - 1 - i)
  let F : Polynomial (MvPolynomial (Fin S.g) S.C') :=
    X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i
  have hdeg : (∑ i ∈ Finset.range n, C (c i) * X ^ i).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi =>
      (Polynomial.degree_C_mul_X_pow_le i (c i)).trans_lt
        (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  have hFm : F.Monic := Polynomial.monic_X_pow_add hdeg
  refine ⟨ev S D, F, AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.ev_mem_FF0 S D, hd0, hFm, ?_, ?_⟩
  · show (X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i).natDegree = n
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · have hterm : ∀ i ∈ Finset.range n,
        ev S (c i) * (ev S D * x1) ^ i = ev S D ^ n * (b i * x1 ^ i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hprod : ev S (Q i) * ∏ j ∈ (Finset.range n).erase i, ev S (Q j) = ev S D := by
        rw [Finset.mul_prod_erase _ (fun j => ev S (Q j)) hi, hD, map_prod]
      have hbq : b i * ev S (Q i) = ev S (P i) := by
        rw [hPQ i, div_mul_cancel₀ _ (hQ i)]
      have hn : ev S D ^ n = ev S D * ev S D ^ (n - 1 - i) * ev S D ^ i := by
        rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
      simp only [c, map_mul, map_prod, map_pow]
      rw [hn, mul_pow, ← hbq]
      linear_combination (b i * ev S D ^ (n - 1 - i) * ev S D ^ i * x1 ^ i) * hprod
    show (X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i).eval₂ (ev S) (ev S D * x1) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, ← mul_add, hx1, mul_zero]

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
