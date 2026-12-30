import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.UnipotentRadical.LongPart

set_option linter.unusedSimpArgs false

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

variable {d : Bool}

def XX (x : RadicalRoot d n → R) : Matrix (Fin n) (Fin n) R :=
  of fun a b => if h : a < b ∨ (a = b ∧ d = true) then x ⟨(a, b), h⟩ else 0

theorem sum_roots_smul_eq_sum_sum {M : Type} [AddCommGroup M] [Module R M] (x : RadicalRoot d n → R) (Φ : Fin n → Fin n → M) :
    ∑ α : RadicalRoot d n, x α • Φ α.1.1 α.1.2 = ∑ a, ∑ b, XX x a b • Φ a b := by
  let F : Fin n × Fin n → M := fun p => XX x p.1 p.2 • Φ p.1 p.2
  have h1 : ∀ α : RadicalRoot d n, x α • Φ α.1.1 α.1.2 = F α.1 := by
    intro α
    simp only [F, XX, of_apply]
    rw [dif_pos α.2]
  calc _ = ∑ α : RadicalRoot d n, F α.1 := Finset.sum_congr rfl fun α _ => h1 α
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∨ (p.1 = p.2 ∧ d = true)), F p :=
        (Finset.sum_subtype _ (by simp) F).symm
    _ = ∑ p, F p := Finset.sum_filter_of_ne fun p _ hp => by
        by_contra h
        exact hp (by simp only [F, XX, of_apply]; rw [dif_neg h, zero_smul])
    _ = _ := Fintype.sum_prod_type _

theorem sk_eq (x : RadicalRoot d n → R) : sk x = XX x - (XX x)ᵀ := by
  ext i j
  simp only [sk, XX, of_apply, Matrix.sub_apply, transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · have h' : ¬ (j < i ∨ (j = i ∧ d = true)) := by
      rintro (h1 | ⟨rfl, -⟩)
      · exact absurd h1 h.not_gt
      · exact absurd h (lt_irrefl _)
    rw [dif_pos h, dif_pos (Or.inl h), dif_neg h', sub_zero]
  · simp
  · have h' : ¬ (i < j ∨ (i = j ∧ d = true)) := by
      rintro (h1 | ⟨rfl, -⟩)
      · exact absurd h1 h.not_gt
      · exact absurd h (lt_irrefl _)
    rw [dif_neg h.not_gt, dif_pos h, dif_neg h', dif_pos (Or.inl h), zero_sub]

theorem sum_G (x : RadicalRoot d n → R) (y : Fin n → R) :
    ∑ α : RadicalRoot d n, x α • (y α.1.1 • eM R α.1.2 - y α.1.2 • eM R α.1.1) = lc (eM R) (y ᵥ* sk x) := by
  rw [sum_roots_smul_eq_sum_sum x fun a b => y a • eM R b - y b • eM R a, sk_eq, Matrix.vecMul_sub, lc_sub]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
  congr 1
  · rw [Finset.sum_comm]
    simp [lc, vecMul, dotProduct, Finset.sum_smul, mul_comm]
  · simp [lc, vecMul, dotProduct, Finset.sum_smul, mul_comm]

theorem sh_add (x y : RadicalRoot d n → R) : sh (x + y) = sh x + sh y := by
  ext i; simp only [sh, Pi.add_apply]; split_ifs <;> simp
theorem shortPart_bracket_eq_zero (x y : RadicalRoot d n → R) : sh (br x y) = 0 := by
  ext i; simp only [sh, br, Pi.zero_apply]; split_ifs
  · ring
  · rfl
theorem sk_add (x y : RadicalRoot d n → R) : sk (x + y) = sk x + sk y := by
  ext i j; simp only [sk, of_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp [add_comm]
theorem skewPart_bracket (x y : RadicalRoot d n → R) : sk (br x y) = vecMulVec (sh y) (sh x) - vecMulVec (sh x) (sh y) := by
  ext i j
  simp only [sk, br, of_apply, Matrix.sub_apply, vecMulVec_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_pos h]; ring
  · simp [mul_comm]
  · rw [dif_neg h.not_gt, dif_pos h]; ring

section
variable (H : Rel R n)
include H

theorem cjV (x : RadicalRoot d n → R) (y u : Fin n → R) (t : R) : (lc (fM R) y + t • pM R n + lc (eM R) u) * nM x =
    nM x * (lc (fM R) y + (t + y ⬝ᵥ sh x) • pM R n + lc (eM R) (u + y ᵥ* sk x - (y ⬝ᵥ sh x + 2 * t) • sh x)) := by
  have h1 := lc_fM_mul_one_add_lc_eM_mul_pM H y (sh x)
  have h2 := pM_mul_one_add_lc_eM_mul_pM H (sh x)
  have h3 := lc_eM_commute_one_add_lc_eM_mul_pM H u (sh x)
  have h4 := linearCombination_fM_mul_longRootProduct H x y Finset.univ.toList
  rw [Finset.sum_map_toList, sum_G] at h4
  have h5 := (commute_longRootProduct x Finset.univ.toList (pM R n) fun j l => q_p H j l).eq.symm
  have h6 := (commute_longRootProduct x Finset.univ.toList _ fun j l => q_e H j l u).eq.symm
  have h7 := (commute_longRootProduct x Finset.univ.toList _ fun j l => q_e H j l (sh x)).eq.symm
  rw [unipotentMatrix_eq_mul_longRootProduct, lc_sub, lc_add, lc_smul]
  generalize (1 + lc (eM R) (sh x) * pM R n) = P at *
  generalize LongRootProduct x Finset.univ.toList = Q at *
  generalize lc (eM R) (y ᵥ* sk x) = W at *
  generalize lc (fM R) y = φ at *
  generalize lc (eM R) (sh x) = a at *
  generalize lc (eM R) u = E at *
  generalize pM R n = ε at *
  generalize y ⬝ᵥ sh x = c at *
  linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul, mul_one, one_mul, mul_neg, neg_mul, smul_neg, mul_zero, zero_mul, smul_zero]; module)) h1 * Q + t • (h2 * Q) + h3 * Q + P * h4 + (c + t) • (P * h5) + P * h6 - (c + 2 * t) • (P * h7)

theorem cjF (x : RadicalRoot d n → R) (y : Fin n → R) : lc (fM R) y * nM x =
    nM x * (lc (fM R) y + (y ⬝ᵥ sh x) • pM R n + lc (eM R) (y ᵥ* sk x - (y ⬝ᵥ sh x) • sh x)) := by
  have := cjV H x y 0 0
  simpa [lc_zero] using this
theorem cjE (x : RadicalRoot d n → R) (u : Fin n → R) : lc (eM R) u * nM x = nM x * lc (eM R) u := by
  have := cjV H x 0 u 0
  simpa [lc_zero] using this

theorem longRootProduct_row_empty (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : LongRootProduct x l (oo n) = Pi.single (oo n) 1 := by
  induction l with
  | nil => simp [LongRootProduct, Matrix.one_apply, Pi.single_apply, funext_iff, eq_comm]
  | cons a l ih =>
    have e1 : LongRootProduct x (a :: l) = LongRootProduct x l + x a • (eM R a.1.1 * (eM R a.1.2 * LongRootProduct x l)) := by
      simp [LongRootProduct, add_mul, mul_assoc]
    rw [e1]
    ext B
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply_eq_vecMul, H.vacuumVectorRelations.1, ih]
    simp

theorem unipotentMatrix_row_empty (x : RadicalRoot d n → R) : nM x (oo n) = Pi.single (oo n) 1 := by
  have e1 : nM x = LongRootProduct x Finset.univ.toList + lc (eM R) (sh x) * (pM R n * LongRootProduct x Finset.univ.toList) := by
    rw [unipotentMatrix_eq_mul_longRootProduct, add_mul, one_mul, mul_assoc]
  have e2 : lc (eM R) (sh x) (oo n) = 0 := by
    ext B
    simp [lc, Matrix.sum_apply, H.vacuumVectorRelations.1]
  rw [e1]
  ext B
  rw [Matrix.add_apply, Matrix.mul_apply_eq_vecMul, e2, longRootProduct_row_empty H]
  simp
end

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
