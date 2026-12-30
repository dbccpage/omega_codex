import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem exists_relation_derivative_ne_zero [CharZero CC] (K : Subfield CC) {f : CC} (hf : isAlgebraicOverSubfield K f) :
    ∃ (N : ℕ) (a : ℕ → CC), (∀ n, a n ∈ K) ∧
      ∑ n ∈ Finset.range (N + 1), a n * f ^ n = 0 ∧
      ∑ n ∈ Finset.range (N + 1), a n * (n : CC) * f ^ (n - 1) ≠ 0 := by
  classical
  have hex : ∃ n, ∃ q : CC[X], q ≠ 0 ∧ (∀ k, q.coeff k ∈ K) ∧ q.eval f = 0 ∧ q.natDegree = n := by
    obtain ⟨q, hq0, hqK, hqf⟩ := hf
    exact ⟨q.natDegree, q, hq0, hqK, hqf, rfl⟩
  obtain ⟨q, hq0, hqK, hqf, hqN⟩ := Nat.find_spec hex
  have hN0 : q.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, eval_C] at hqf
    apply hq0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hqf, map_zero]
  have hder : q.derivative.eval f ≠ 0 := by
    intro hd
    have hq'0 : q.derivative ≠ 0 := Polynomial.derivative_ne_zero.2 hN0
    have hlt := Polynomial.natDegree_derivative_lt hN0
    have hK' : ∀ k, q.derivative.coeff k ∈ K := by
      intro k
      rw [Polynomial.coeff_derivative]
      exact mul_mem (hqK _) (by
        have : ((k : CC) + 1) = ((k + 1 : ℕ) : CC) := by push_cast; ring
        rw [this]; exact natCast_mem K _)
    have := Nat.find_min' hex ⟨q.derivative, hq'0, hK', hd, rfl⟩
    omega
  refine ⟨q.natDegree, fun n => q.coeff n, hqK, ?_, ?_⟩
  · rw [← Polynomial.eval_eq_sum_range]; exact hqf
  · rw [Polynomial.derivative_eval, Polynomial.sum_over_range] at hder
    · exact hder
    · intro n; simp

theorem exists_mvPolynomial_eval_eq_of_mem_adjoin₂ (S : gaussFieldSetting p CC) {x : CC}
    (hx : x ∈ Subring.closure ((S.C' : Set CC) ∪ Set.range S.y)) :
    ∃ P : MvPolynomial (Fin S.g) S.C', MvPolynomial.eval₂ S.C'.subtype S.y P = x := by
  have hle : Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) ≤
      (MvPolynomial.eval₂Hom S.C'.subtype S.y).range := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨z, hz⟩, by simp⟩
    · exact ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨P, hP⟩ := hle hx
  exact ⟨P, hP⟩

theorem exists_monomial_relation_derivative_ne_zero [CharZero CC] (S : gaussFieldSetting p CC) {f : CC}
    (hf : isAlgebraicOverSubfield (gaussRationalFunctionField S) f) :
    ∃ (s : Finset (Σ _ : ℕ, Fin S.g →₀ ℕ)) (c : (Σ _ : ℕ, Fin S.g →₀ ℕ) → CC),
      (∀ m ∈ s, c m ∈ S.C' ∧ ‖c m‖ ≤ 1) ∧
      ∑ m ∈ s, c m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ m.1 = 0 ∧
      ∑ m ∈ s, (m.1 : CC) * c m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ (m.1 - 1) ≠ 0 := by
  classical
  obtain ⟨N, a, haK, ha0, ha1⟩ := exists_relation_derivative_ne_zero (gaussRationalFunctionField S) hf
  have hfrac : ∀ n, ∃ y z : CC, y ∈ Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) ∧
      z ∈ Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) ∧ z ≠ 0 ∧ a n = y / z := by
    intro n
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (haK n)
    by_cases hz0 : z = 0
    · refine ⟨0, 1, Subring.zero_mem _, Subring.one_mem _, one_ne_zero, ?_⟩
      rw [← hyz, hz0, div_zero, zero_div]
    · exact ⟨y, z, hy, hz, hz0, hyz.symm⟩
  choose num den hnum hden hden0 hnd using hfrac
  set R := Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) with hR
  set d : CC := ∏ n ∈ Finset.range (N + 1), den n with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => hden0 n
  have hb : ∀ n ∈ Finset.range (N + 1), d * a n ∈ R := by
    intro n hn
    have e : d * a n = num n * ∏ m ∈ (Finset.range (N + 1)).erase n, den m := by
      rw [hd, ← Finset.mul_prod_erase _ _ hn, hnd n]
      field_simp [hden0 n]
    rw [e]
    exact mul_mem (hnum n) (prod_mem fun m _ => hden m)
  have hP : ∀ n, ∃ P : MvPolynomial (Fin S.g) S.C', n ∈ Finset.range (N + 1) →
      MvPolynomial.eval₂ S.C'.subtype S.y P = d * a n := by
    intro n
    by_cases hn : n ∈ Finset.range (N + 1)
    · obtain ⟨P, hP⟩ := exists_mvPolynomial_eval_eq_of_mem_adjoin₂ S (hb n hn)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose P hPe using hP
  have hexp : ∀ n ∈ Finset.range (N + 1), d * a n =
      ∑ I ∈ (P n).support, (((P n).coeff I : S.C') : CC) * ∏ i, S.y i ^ I i := by
    intro n hn
    rw [← hPe n hn, MvPolynomial.eval₂_eq']
    rfl
  set s : Finset (Σ _ : ℕ, Fin S.g →₀ ℕ) := (Finset.range (N + 1)).sigma fun n => (P n).support
  set c0 : (Σ _ : ℕ, Fin S.g →₀ ℕ) → CC := fun m => (((P m.1).coeff m.2 : S.C') : CC)
  have hsum0 : ∑ m ∈ s, c0 m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ m.1 = 0 := by
    rw [Finset.sum_sigma]
    have : ∀ n ∈ Finset.range (N + 1), ∑ I ∈ (P n).support,
        c0 ⟨n, I⟩ * (∏ i, S.y i ^ (I : Fin S.g → ℕ) i) * f ^ n = d * a n * f ^ n := by
      intro n hn
      rw [hexp n hn, Finset.sum_mul]
    rw [Finset.sum_congr rfl this]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ha0, mul_zero]
  have hsum1 : ∑ m ∈ s, (m.1 : CC) * c0 m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ (m.1 - 1) =
      d * ∑ n ∈ Finset.range (N + 1), a n * (n : CC) * f ^ (n - 1) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have e : d * (a n * (n : CC) * f ^ (n - 1)) = (n : CC) * (d * a n) * f ^ (n - 1) := by ring
    rw [e, hexp n hn, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (∑ m ∈ s, ‖c0 m‖ + 1) hp1
  have hlam : ‖(p : CC) ^ M‖ = ((p : ℝ) ^ M)⁻¹ := by rw [norm_pow, S.norm_p, inv_pow]
  have hpM : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by linarith) M
  have hlam0 : (p : CC) ^ M ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlam
    exact (inv_pos.2 hpM).ne' hlam.symm
  refine ⟨s, fun m => (p : CC) ^ M * c0 m, fun m hm => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact mul_mem (pow_mem (natCast_mem _ _) _) ((P m.1).coeff m.2).2
  · rw [norm_mul, hlam]
    have hle : ‖c0 m‖ ≤ ∑ m ∈ s, ‖c0 m‖ :=
      Finset.single_le_sum (f := fun m => ‖c0 m‖) (fun _ _ => norm_nonneg _) hm
    rw [inv_mul_le_iff₀ hpM, mul_one]
    linarith
  · simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [hsum0, mul_zero]
  · have e : ∑ m ∈ s, (m.1 : CC) * ((p : CC) ^ M * c0 m) * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) *
        f ^ (m.1 - 1) = (p : CC) ^ M * ∑ m ∈ s, (m.1 : CC) * c0 m *
        (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ (m.1 - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [e, hsum1]
    exact mul_ne_zero hlam0 (mul_ne_zero hd0 ha1)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
