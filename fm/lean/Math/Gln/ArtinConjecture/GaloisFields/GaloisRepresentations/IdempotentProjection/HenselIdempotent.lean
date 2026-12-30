import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.NewtonIteration
set_option autoImplicit false
open scoped Matrix Classical
open ArtinGalois.Lift Polynomial ArtinGaloisProofs.B3proj
noncomputable section
namespace ArtinGaloisProofs.NewtonIdempotentProjection
variable {n : ℕ} {A : Type} [CommRing A]

theorem dvd_mem' {I : Ideal A[X]} {a b : A[X]} (h : a ∣ b) (ha : a ∈ I) : b ∈ I := by
  obtain ⟨u, rfl⟩ := h; exact I.mul_mem_right u ha

theorem hensel [IsNoetherianRing A] [IsLocalRing A] (hA : IsAdicComplete (Ring.jacobson A) A) {c : A} (hc : c * 2 = 1)
    (M : Matrix (Fin n) (Fin n) A) (hM : Cong (Ring.jacobson A) M (1 - (2 : A) • eb n A)) :
    ∃ P : A[X], aeval M P * aeval M P = aeval M P ∧ Cong (Ring.jacobson A) (aeval M P) (eb n A) := by
  set J := Ring.jacobson A with hJ
  set S : Matrix (Fin n) (Fin n) A := 1 - (2 : A) • eb n A with hS
  have hSS : S * S = 1 := by
    simp only [hS, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, eb_mul_self]
    module
  have hD : EntriesInIdealPow J 1 (M - S) := cong_iff.mp hM
  have hD' : EntriesInIdealPow J 1 (S - M) := fun i j => by rw [← neg_sub, Matrix.neg_apply]; exact neg_mem (hD i j)
  have hN : EntriesInIdealPow J 1 (M * M - 1) := by
    have e : M * M - 1 = (M - S) * (M - S) + (M - S) * S + S * (M - S) + (S * S - 1) := by noncomm_ring
    rw [e, hSS, sub_self, add_zero]
    exact (((hD.mul hD).mono (by norm_num)).add (hD.mul_right S)).add (hD.mul_left S)
  set s : A[X] := X ^ 2 - 1 with hs
  have hsm : s.Monic := by simpa using monic_X_pow_sub_C (1 : A) two_ne_zero
  have hsd : s.natDegree = 2 := by simpa using natDegree_X_pow_sub_C (n := 2) (r := (1 : A))
  set Φ : A[X] := (M * M - 1).charpoly.comp s with hΦdef
  have hΦ : Φ.Monic := (Matrix.charpoly_monic _).comp hsm (by rw [hsd]; norm_num)
  have hsN : aeval M s = M * M - 1 := by simp [hs, pow_two]
  have hev : aeval M Φ = 0 := by rw [hΦdef, aeval_comp, hsN, Matrix.aeval_self_charpoly]
  have hχ : ((M * M - 1).charpoly - X ^ n).map (Ideal.Quotient.mk J) = 0 := by
    rw [Polynomial.map_sub, ← Matrix.charpoly_map, Polynomial.map_pow, map_X]
    have h0 : (M * M - 1).map (Ideal.Quotient.mk J) = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
      simpa using hN i j
    rw [h0, Matrix.charpoly_zero, Fintype.card_fin, sub_self]
  have hsn : s ^ n ∈ L J Φ 1 := by
    have h1 : Φ - s ^ n ∈ Ideal.map C (J ^ 1) := by
      rw [pow_one]; apply mem_of_map_eq_zero
      have : Φ - s ^ n = ((M * M - 1).charpoly - X ^ n).comp s := by rw [hΦdef, sub_comp, X_pow_comp]
      rw [this, Polynomial.map_comp, hχ, zero_comp]
    have h2 : Φ ∈ L J Φ 1 := Ideal.mem_sup_right (Ideal.mem_span_singleton_self Φ)
    have : s ^ n = Φ - (Φ - s ^ n) := by ring
    rw [this]; exact sub_mem h2 (Ideal.mem_sup_left h1)
  set q0 : A[X] := C c * (1 - X) with hq0
  have ht0 : q0 ^ 2 - q0 = C (c * c) * s := by
    have hc' : C c * 2 - 1 = (0 : A[X]) := by
      have h := congrArg (C : A →+* A[X]) hc
      rw [C_mul, map_ofNat, C_1] at h
      rw [h, sub_self]
    rw [hq0, hs, C_mul]; linear_combination ((1 - X) * C c) * hc'
  have htm : ∀ m, (q0 ^ 2 - q0) ^ (n * m) ∈ L J Φ m := by
    intro m
    apply L_pow J Φ m
    rw [pow_mul]
    apply Ideal.pow_mem_pow
    rw [ht0, mul_pow]
    exact Ideal.mul_mem_left _ _ hsn
  have hmem : ∀ m k, n * m ≤ k → nq q0 k - nq q0 (n * m) ∈ L J Φ m := fun m k hk =>
    dvd_mem' ((pow_dvd_pow _ (Nat.lt_two_pow_self (n := n * m)).le).trans (pow_dvd_newton_iterate_sub q0 _ k hk)) (htm m)
  have cauchy : ∀ j, ∃ a : A, ∀ m, (nq q0 (n * m) %ₘ Φ).coeff j - a ∈ J ^ m := by
    intro j
    obtain ⟨a, ha⟩ := hA.toIsPrecomplete.prec (f := fun m => (nq q0 (n * m) %ₘ Φ).coeff j) (by
      intro m m' hmm'
      rw [smodEq_smul_top_iff_sub_mem, ← coeff_sub, ← sub_modByMonic, ← neg_sub, neg_modByMonic, coeff_neg]
      exact neg_mem (coeff_mod_mem hΦ (hmem m (n * m') (Nat.mul_le_mul_left n hmm')) j))
    exact ⟨a, fun m => smodEq_smul_top_iff_sub_mem.mp (ha m)⟩
  choose a ha using cauchy
  set P : A[X] := ∑ j ∈ Finset.range Φ.natDegree, C (a j) * X ^ j with hPdef
  have hP : ∀ m, P - nq q0 (n * m) ∈ L J Φ m := by
    intro m
    have h1 : P - nq q0 (n * m) %ₘ Φ ∈ Ideal.map C (J ^ m) := by
      rw [Ideal.mem_map_C_iff]; intro j
      rw [coeff_sub, hPdef, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      by_cases hj : j < Φ.natDegree
      · rw [if_pos hj, ← neg_sub]; exact neg_mem (ha j m)
      · rw [if_neg hj, coeff_mod_high hΦ (not_lt.mp hj), sub_zero]; exact zero_mem _
    have h2 : nq q0 (n * m) - nq q0 (n * m) %ₘ Φ ∈ Ideal.span {Φ} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨nq q0 (n * m) /ₘ Φ, by rw [sub_eq_iff_eq_add']; exact (modByMonic_add_div _ Φ).symm⟩
    have : P - nq q0 (n * m) = (P - nq q0 (n * m) %ₘ Φ) - (nq q0 (n * m) - nq q0 (n * m) %ₘ Φ) := by ring
    rw [this]; exact sub_mem (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
  refine ⟨P, ?_, ?_⟩
  · have hsq : ∀ m, P * P - P ∈ L J Φ m := by
      intro m
      have e : P * P - P = (P - nq q0 (n * m)) * (P + nq q0 (n * m) - 1) +
          (nq q0 (n * m) ^ 2 - nq q0 (n * m)) := by ring
      rw [e]
      exact add_mem (Ideal.mul_mem_right _ _ (hP m))
        (dvd_mem' ((pow_dvd_pow _ (Nat.lt_two_pow_self (n := n * m)).le).trans (dvd_nq_sq_sub_self q0 _)) (htm m))
    have h0 : aeval M P * aeval M P - aeval M P = 0 := haus fun m => by
      rw [← map_mul, ← map_sub]; exact eval_mem hev (hsq m)
    exact sub_eq_zero.mp h0
  · rw [cong_iff]
    have e : aeval M P - eb n A = aeval M (P - nq q0 (n * 1)) + aeval M (nq q0 (n * 1) - nq q0 0) +
        (aeval M q0 - eb n A) := by
      simp only [map_sub]; simp only [nq]; abel
    rw [e]
    refine (EntriesInIdealPow.add (EntriesInIdealPow.add (eval_mem hev (hP 1)) ?_) ?_)
    · obtain ⟨u, hu⟩ := pow_dvd_newton_iterate_sub q0 0 (n * 1) (Nat.zero_le _)
      rw [hu, map_mul]
      refine EntriesInIdealPow.mul_right ?_ _
      have : nq q0 0 = q0 := rfl
      rw [this, pow_zero, pow_one, ht0, map_mul, aeval_C, hsN]
      exact hN.mul_left _
    · have e3 : aeval M q0 - eb n A = algebraMap A _ c * (S - M) := by
        simp only [hq0, map_mul, aeval_C, map_sub, map_one, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, hS, smul_sub, smul_smul, hc, one_smul]
        abel
      rw [e3]; exact hD'.mul_left _

end ArtinGaloisProofs.NewtonIdempotentProjection
