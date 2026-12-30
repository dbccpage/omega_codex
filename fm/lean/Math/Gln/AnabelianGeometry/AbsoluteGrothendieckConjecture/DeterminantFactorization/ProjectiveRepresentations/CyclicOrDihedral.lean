import Mathlib
namespace AbsoluteGrothendieck.DeterminantFactorization.ProjectiveRepresentations
open Matrix
variable {k : Type} [Field k]

theorem scalar_add_nilpotent_pow_succ (a : k) (N : Matrix (Fin 2) (Fin 2) k) (hN : N * N = 0) (m : ℕ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) k) + N) ^ (m + 1) = a ^ (m + 1) • 1 + ((m + 1 : ℕ) * a ^ m : k) • N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hN, smul_zero, add_zero,
      smul_smul, smul_add]
    push_cast
    module

theorem exists_diagonalization_of_pow_scalar [CharZero k] [IsAlgClosed k] (Z : Matrix (Fin 2) (Fin 2) k) (hd : Z.det ≠ 0)
    (hZ : ¬ ∃ c : k, Z = c • 1) (m : ℕ) (hm : ∃ c : k, Z ^ (m + 1) = c • 1) :
    ∃ (T : Matrix (Fin 2) (Fin 2) k) (a b : k), T.det ≠ 0 ∧ a ≠ b ∧ Z * T = T * !![a, 0; 0, b] := by
  by_cases h0 : Z 0 1 = 0 ∧ Z 1 0 = 0
  · refine ⟨1, Z 0 0, Z 1 1, by simp, fun h => hZ ⟨Z 0 0, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2, h]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : k) * Polynomial.X ^ 2 + Polynomial.C (-(Z 0 0 + Z 1 1)) * Polynomial.X +
      Polynomial.C (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0)) (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at ha
  have hab : a ≠ Z 0 0 + Z 1 1 - a := fun h => by
    have hN : (Z - a • 1) * (Z - a • 1) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -ha + (a - Z 0 0) * h
      · linear_combination (-Z 0 1) * h
      · linear_combination (-Z 1 0) * h
      · linear_combination -ha + (a - Z 1 1) * h
    have ha0 : a ≠ 0 := fun h1 => hd (by rw [det_fin_two]; rw [h1] at ha; linear_combination ha)
    obtain ⟨c, hc⟩ := hm
    have h1 := scalar_add_nilpotent_pow_succ a _ hN m
    rw [add_sub_cancel, hc] at h1
    have e : ((m + 1 : ℕ) * a ^ m : k) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ ha0)
    have h2 := congrFun (congrFun h1 0) 1
    have h3 := congrFun (congrFun h1 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ne_eq, zero_ne_one,
      not_false_eq_true, one_apply_ne, one_ne_zero, mul_zero, zero_add, sub_zero] at h2 h3
    exact h0 ⟨(mul_eq_zero.1 h2.symm).resolve_left e, (mul_eq_zero.1 h3.symm).resolve_left e⟩
  by_cases h1 : Z 0 1 = 0
  · have h2 : Z 1 0 ≠ 0 := fun h => h0 ⟨h1, h⟩
    refine ⟨!![a - Z 1 1, Z 0 0 - a; Z 1 0, Z 1 0], a, _, ?_, hab, ?_⟩
    · rw [det_fin_two_of]
      intro h
      exact mul_ne_zero h2 (sub_ne_zero.2 hab) (by linear_combination h)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -ha
      · linear_combination -ha
      · ring
      · ring
  · refine ⟨!![Z 0 1, Z 0 1; a - Z 0 0, Z 1 1 - a], a, _, ?_, hab, ?_⟩
    · rw [det_fin_two_of]
      intro h
      exact mul_ne_zero h1 (sub_ne_zero.2 hab) (by linear_combination -h)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · ring
      · linear_combination -ha
      · linear_combination -ha

theorem diagonal_or_antidiagonal_of_mul_eq_smul (G : Matrix (Fin 2) (Fin 2) k) {a b c : k} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : G * !![a, 0; 0, b] = c • (!![a, 0; 0, b] * G)) : (G 0 1 = 0 ∧ G 1 0 = 0) ∨ (G 0 0 = 0 ∧ G 1 1 = 0) := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h00 h01 h10 h11
  by_cases hc : c = 1
  · subst hc
    exact Or.inl ⟨mul_left_cancel₀ (sub_ne_zero.2 hab) (by linear_combination -h01),
      mul_left_cancel₀ (sub_ne_zero.2 hab) (by linear_combination h10)⟩
  · exact Or.inr ⟨mul_left_cancel₀ (mul_ne_zero ha (sub_ne_zero.2 hc)) (by linear_combination -h00),
      mul_left_cancel₀ (mul_ne_zero hb (sub_ne_zero.2 hc)) (by linear_combination -h11)⟩

theorem projectiveRep_cyclic_or_dihedral {P : Type} [Group P] [Finite P] (K : Subgroup P) (L : P → Matrix (Fin 2) (Fin 2) k)
    (hd : ∀ g, (L g).det ≠ 0) (hm : ∀ g h, ∃ c : k, c ≠ 0 ∧ L (g * h) = c • (L g * L h))
    (hK : ∀ g, (∃ c : k, L g = c • 1) → g ∈ K)
    (hs : ∀ g, (L g 0 1 = 0 ∧ L g 1 0 = 0) ∨ (L g 0 0 = 0 ∧ L g 1 1 = 0)) :
    (∃ s : P, ∀ g, ∃ n : ℤ, ∃ u ∈ K, g = s ^ n * u) ∨ ∀ g, ∃ u : P, u ^ 2 ∈ K ∧ (u * g) ^ 2 ∈ K := by
  have anti : ∀ g, L g 0 0 = 0 ∧ L g 1 1 = 0 → g ^ 2 ∈ K := fun g h => by
    obtain ⟨c, -, hc⟩ := hm g g
    refine hK _ ⟨c * (L g 0 1 * L g 1 0), ?_⟩
    rw [sq, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2, mul_comm]
  by_cases hall : ∀ g, L g 0 1 = 0 ∧ L g 1 0 = 0
  · left
    have nz : ∀ g, L g 0 0 ≠ 0 ∧ L g 1 1 ≠ 0 := fun g => by
      have := hd g
      rw [det_fin_two, (hall g).1, zero_mul, sub_zero] at this
      exact mul_ne_zero_iff.1 this
    have mul : ∀ g h, L (g * h) 0 0 / L (g * h) 1 1 = L g 0 0 / L g 1 1 * (L h 0 0 / L h 1 1) := fun g h => by
      obtain ⟨c, hc0, hc⟩ := hm g h
      have := nz g
      have := nz h
      rw [hc]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, (hall g).1, (hall g).2, smul_eq_mul,
        zero_mul, add_zero, zero_add]
      rw [mul_div_mul_left _ _ hc0, mul_div_mul_comm]
    let χ : P →* kˣ := MonoidHom.mk' (fun g => Units.mk0 _ (div_ne_zero (nz g).1 (nz g).2))
      fun g h => Units.ext (mul g h)
    have : IsCyclic (P ⧸ χ.ker) := isCyclic_of_injective_ringHom
      ((Units.coeHom k).comp (QuotientGroup.kerLift χ)) (Units.val_injective.comp (QuotientGroup.kerLift_injective χ))
    obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := P ⧸ χ.ker)
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨s, fun g => ?_⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hq (g : P ⧸ χ.ker))
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
    refine ⟨n, _, hK _ ⟨L ((s ^ n)⁻¹ * g) 1 1, ?_⟩, (mul_inv_cancel_left _ _).symm⟩
    have e : L ((s ^ n)⁻¹ * g) 0 0 / L ((s ^ n)⁻¹ * g) 1 1 = 1 := congrArg Units.val hn
    rw [div_eq_one_iff_eq (nz _).2] at e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, (hall _).1, (hall _).2]
  · right
    obtain ⟨g0, hg0⟩ := not_forall.1 hall
    have a0 := (hs g0).resolve_left hg0
    intro g
    rcases hs g with h | h
    · refine ⟨g0, anti g0 a0, anti _ ?_⟩
      obtain ⟨c, -, hc⟩ := hm g0 g
      simp [hc, Matrix.mul_apply, Fin.sum_univ_two, a0.1, a0.2, h.1, h.2]
    · exact ⟨1, by simp, by simpa using anti g h⟩
end AbsoluteGrothendieck.DeterminantFactorization.ProjectiveRepresentations
