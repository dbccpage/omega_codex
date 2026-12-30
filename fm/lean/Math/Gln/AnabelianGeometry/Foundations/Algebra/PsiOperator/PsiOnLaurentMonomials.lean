import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.PsiOnMonomials

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiIterateUnitTerm

open FrobeniusLevelData PsiThetaBasic PsiOnPowers

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem isUnit_frobenius_iterate (k : ℕ) {G : X.A} (hG : IsUnit G) : IsUnit (X.Dt.si^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.map X.Dt.si

theorem G0_unit (x0 : Fin X.t → ℕ) : IsUnit (∏ j, X.H j ^ (Function.update x0 X.ist 0) j) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
    (fun j _ => ((X.h j).isUnit.pow _).pow _)

theorem exists_isUnit_theta_iterate_eq_psi_iterate_mul (n0 : ℕ) (x0 : Fin X.t → ℕ) (N : ℕ) :
    ∃ G : X.A, IsUnit G ∧ ∀ z, (X.ThetaOperator₂ n0 x0 0)^[N] z = ψ^[n0 * N] (G * z) := by
  induction N with
  | zero => exact ⟨1, isUnit_one, fun z => by simp⟩
  | succ N ih =>
    obtain ⟨G, hG, hGz⟩ := ih
    refine ⟨X.Dt.si^[n0 * N] (∏ j, X.H j ^ (Function.update x0 X.ist 0) j) * G,
      (isUnit_frobenius_iterate _ (G0_unit x0)).mul hG, fun z => ?_⟩
    rw [Function.iterate_succ_apply', hGz, Th_def, ← psi_iterate_frobenius_iterate_mul, ← Function.iterate_add_apply,
      show n0 + n0 * N = n0 * (N + 1) by ring, mul_assoc]

theorem psi_iterate_smul (hX : X.IsFrobeniusLevelData) (M : ℕ) (c : X.Wk) (a : X.A) : ψ^[M] (c • a) = c • ψ^[M] a := by
  rw [Algebra.smul_def, Algebra.smul_def, ← frobenius_iterate_algebraMap hX M c, psi_iterate_frobenius_iterate_mul, frobenius_iterate_algebraMap hX M c]

theorem psi_iterate_sum (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → X.A) :
    ψ^[M] (∑ i ∈ s, f i) = ∑ i ∈ s, ψ^[M] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psi_iterate_apply_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psi_iterate_add, ih]

theorem frobenius_inv_coordinate_eq_pow (hX : X.IsFrobeniusLevelData) {v : X.A} (hv : X.Dt.y * v = 1) : X.Dt.si v = v ^ X.q := by
  have h1 : X.Dt.si X.Dt.y * X.Dt.si v = 1 := by rw [← map_mul, hv, map_one]
  rw [PAdicIdealPowers.si_y_eq_y_pow_q hX] at h1
  calc X.Dt.si v = (X.Dt.y * v) ^ X.q * X.Dt.si v := by rw [hv, one_pow, one_mul]
    _ = v ^ X.q * (X.Dt.y ^ X.q * X.Dt.si v) := by ring
    _ = v ^ X.q := by rw [h1, mul_one]

theorem psi_iterate_pow_mul_inv_pow (hX : X.IsFrobeniusLevelData) {v : X.A} (hv : X.Dt.y * v = 1) (M d i : ℕ) (hd : d < X.q ^ M)
    (hi : i < X.q ^ M + d) :
    ψ^[M] (X.Dt.y ^ i * v ^ d) = if i = d then 1 else 0 := by
  by_cases hid : d ≤ i
  · have e : X.Dt.y ^ i * v ^ d = X.Dt.y ^ (i - d) := by
      rw [show i = (i - d) + d by omega, pow_add, mul_assoc, ← mul_pow, hv, one_pow, mul_one,
        Nat.add_sub_cancel]
    rw [e, psi_iterate_y_pow_of_lt hX M _ (by omega)]
    by_cases h : i = d
    · simp [h]
    · rw [if_neg (by omega), if_neg h]
  · replace hid := not_le.mp hid
    set e := d - i with he
    have e1 : X.Dt.y ^ i * v ^ d = X.Dt.si^[M] v * X.Dt.y ^ (X.q ^ M - e) := by
      rw [frobenius_iterate_eq_pow_pow M v (frobenius_inv_coordinate_eq_pow hX hv)]
      have : v ^ d = v ^ i * v ^ e := by rw [← pow_add]; congr 1; omega
      rw [this, ← mul_assoc, ← mul_pow, hv, one_pow, one_mul]
      have h2 : v ^ (X.q ^ M) = v ^ e * v ^ (X.q ^ M - e) := by rw [← pow_add]; congr 1; omega
      rw [h2, mul_assoc, ← mul_pow, mul_comm v, hv, one_pow, mul_one]
    rw [e1, psi_iterate_frobenius_iterate_mul, psi_iterate_y_pow_of_lt hX M _ (by omega), if_neg (by omega), if_neg (by omega),
      mul_zero]

end PsiIterateUnitTerm
end Hzk
end G
end PadicSections
