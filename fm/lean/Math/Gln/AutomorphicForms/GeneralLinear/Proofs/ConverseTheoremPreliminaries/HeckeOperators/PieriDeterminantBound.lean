import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.PieriBidiagonal

open Matrix Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriBound

variable {n : ℕ}

theorem M_zero_of (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : Fin n → ℤ) (hl : Antitone l) (I : Finset (Fin n))
    (h : ¬ Antitone (l + ind I)) : (M U (l + ind I)).det = 0 := by
  classical
  simp only [Antitone, not_forall] at h
  obtain ⟨p, q, hpq, hlt⟩ := h
  simp only [Pi.add_apply, ind, not_le] at hlt
  have hq : l q ≤ l p := hl hpq
  have hpI : p ∉ I := by
    intro hp
    by_cases hq' : q ∈ I <;> simp only [hp, hq', if_true, if_false] at hlt <;> omega
  have hqI : q ∈ I := by
    by_contra hq'
    simp only [hpI, hq', if_false] at hlt; omega
  have hpq' : p < q := lt_of_le_of_ne hpq (by rintro rfl; exact hpI hqI)
  have hqS : q ∈ I.filter (fun j => p < j) := by simp [hqI, hpq']
  have hS : (I.filter (fun j => p < j)).Nonempty := ⟨q, hqS⟩
  have hkS := (I.filter (fun j => p < j)).min'_mem hS
  have hkq := (I.filter (fun j => p < j)).min'_le q hqS
  set k := (I.filter (fun j => p < j)).min' hS with hk
  have hkI : k ∈ I := (Finset.mem_filter.mp hkS).1
  have hpk : p < k := (Finset.mem_filter.mp hkS).2
  have hpk' := Fin.lt_def.mp hpk
  set j : Fin n := ⟨k.val - 1, by omega⟩ with hj
  have hjv : j.val + 1 = k.val := by simp only [hj]; omega
  have hjk : j < k := by rw [Fin.lt_def]; omega
  have hpj : p ≤ j := by rw [Fin.le_def]; omega
  have hjI : j ∉ I := by
    intro hjI'
    rcases eq_or_lt_of_le hpj with h' | h'
    · exact hpI (h' ▸ hjI')
    · have : k ≤ j := (I.filter (fun j => p < j)).min'_le j (by simp [hjI', h'])
      exact absurd hjk (not_lt.mpr this)
  have e1 : l j ≤ l p := hl hpj
  have e2 : l k ≤ l j := hl hjk.le
  have e3 : l q ≤ l k := hl hkq
  simp only [hpI, hqI, if_true, if_false] at hlt
  apply det_zero_of_row_eq (ne_of_lt hjk)
  show R U ((l + ind I) j + sh j) = R U ((l + ind I) k + sh k)
  congr 1
  simp only [Pi.add_apply, ind, hjI, hkI, if_true, if_false, sh]
  omega

theorem pow_ev (z : Fin n → ℂ) : ∀ (m : ℕ) (j : Fin n),
    (j.val + m < n - 1 → ((UpperBidiagonalMatrix z) ^ m *ᵥ ev n) j = 0) ∧ (j.val + m = n - 1 → ((UpperBidiagonalMatrix z) ^ m *ᵥ ev n) j = 1)
  | 0, j => by
    simp only [pow_zero, one_mulVec, ev]
    have := j.isLt
    constructor
    · intro h; rw [if_neg]; omega
    · intro h; rw [if_pos]; omega
  | m + 1, j => by
    rw [pow_succ', ← mulVec_mulVec]
    have ih := pow_ev z m
    generalize (UpperBidiagonalMatrix z) ^ m *ᵥ ev n = w at ih ⊢
    constructor
    · intro h
      show ∑ t, UpperBidiagonalMatrix z j t * w t = 0
      apply Finset.sum_eq_zero
      intro t _
      simp only [UpperBidiagonalMatrix]
      split_ifs with h1 h2
      · rw [h1, (ih j).1 (by omega), mul_zero]
      · rw [(ih t).1 (by omega), mul_zero]
      · rw [zero_mul]
    · intro h
      have hj1 : j.val + 1 < n := by omega
      show ∑ t, UpperBidiagonalMatrix z j t * w t = 1
      rw [Finset.sum_eq_single ⟨j.val + 1, hj1⟩]
      · simp only [UpperBidiagonalMatrix]
        rw [if_neg (by simp [Fin.ext_iff]), if_pos trivial, one_mul]
        exact (ih _).2 (by simp only; omega)
      · intro t _ ht
        simp only [UpperBidiagonalMatrix]
        split_ifs with h1 h2
        · rw [h1, (ih j).1 (by omega), mul_zero]
        · exact absurd (Fin.ext h2) ht
        · rw [zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem R_nat (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : Fin n → ℂ) (hU : (U : Matrix (Fin n) (Fin n) ℂ) = UpperBidiagonalMatrix z)
    (m : ℕ) : R U m = (UpperBidiagonalMatrix z) ^ m *ᵥ ev n := by
  rw [R, zpow_natCast, Units.val_pow_eq_pow_val, hU]

theorem M_zero (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : Fin n → ℂ) (hU : (U : Matrix (Fin n) (Fin n) ℂ) = UpperBidiagonalMatrix z) :
    (M U 0).det = 1 := by
  have hs : ∀ k : Fin n, (0 : Fin n → ℤ) k + sh k = ((n - 1 - k.val : ℕ) : ℤ) := by
    intro k; have := k.isLt; simp only [Pi.zero_apply, zero_add, sh]; omega
  rw [det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro k _
    show R U ((0 : Fin n → ℤ) k + sh k) k = 1
    rw [hs, R_nat U z hU]
    exact (pow_ev z _ k).2 (by have := k.isLt; omega)
  · intro k j h
    show R U ((0 : Fin n → ℤ) k + sh k) j = 0
    rw [hs, R_nat U z hU]
    exact (pow_ev z _ j).1 (by have := Fin.lt_def.mp (show j < k from h); have := k.isLt; omega)

theorem pow_norm (C : Matrix (Fin n) (Fin n) ℂ) (Q : ℝ) (hQ : 0 ≤ Q) (hC : ∀ i j, ‖C i j‖ ≤ Q) :
    ∀ (m : ℕ) (j : Fin n), ‖(C ^ m *ᵥ ev n) j‖ ≤ ((n + 1) * Q) ^ m
  | 0, j => by simp only [pow_zero, one_mulVec, ev]; split_ifs <;> simp
  | m + 1, j => by
    rw [pow_succ', ← mulVec_mulVec]
    have ih := pow_norm C Q hQ hC m
    generalize C ^ m *ᵥ ev n = w at ih ⊢
    show ‖∑ t, C j t * w t‖ ≤ _
    have hK : 0 ≤ ((n + 1) * Q) ^ m := by positivity
    calc ‖∑ t, C j t * w t‖ ≤ ∑ t, ‖C j t * w t‖ := norm_sum_le _ _
      _ ≤ ∑ _t : Fin n, Q * ((n + 1) * Q) ^ m := by
          gcongr with t; rw [norm_mul]; exact mul_le_mul (hC j t) (ih t) (norm_nonneg _) hQ
      _ = n * Q * ((n + 1) * Q) ^ m := by simp; ring
      _ ≤ ((n + 1) * Q) ^ (m + 1) := by rw [pow_succ]; nlinarith

theorem det_norm_le (A : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) (h : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A.det‖ ≤ n.factorial * x ^ n := by
  rw [det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), x ^ n := by
        gcongr with σ
        have e : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ = ‖∏ i, A (σ i) i‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        rw [e, norm_prod]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin n, x :=
              Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h _ _)
          _ = x ^ n := by simp
    _ = n.factorial * x ^ n := by simp [Fintype.card_perm]

theorem ex_z (a : Multiset ℂ) (h : a.card = n) : ∃ z : Fin n → ℂ, a = univ.val.map z := by
  subst h
  refine ⟨fun j => a.toList[j.val]'(by simp), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList a]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

end GeneralLinearForms.Proofs₂.PieriBound
