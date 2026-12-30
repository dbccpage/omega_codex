import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks

set_option autoImplicit false

open Polynomial

namespace ArtinGaloisProofs.b1_b13

theorem coe_pow {V : Type} [AddCommGroup V] [Module ℚ V] (γ : V ≃ₗ[ℚ] V) (k : ℕ) :
    ((γ ^ k : V ≃ₗ[ℚ] V) : V →ₗ[ℚ] V) = (γ : V →ₗ[ℚ] V) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    rfl

end ArtinGaloisProofs.b1_b13

namespace ArtinGalois.Data

theorem lemmaB1_3_holds : LemmaB1_3 := by
  intro p hp V _ _ γ hγ x0 hne n hinv
  set T : V →ₗ[ℚ] V := (γ : V →ₗ[ℚ] V) with hT
  have hpow : ∀ k : ℕ, (T ^ k) x0 = (γ ^ k) x0 := fun k => by
    rw [hT, ← ArtinGaloisProofs.b1_b13.coe_pow]
    rfl
  have hy0 : γ x0 - x0 ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := hne
    apply ha
    have h' : γ x0 = x0 := sub_eq_zero.mp h
    generalize (a : ℕ) = k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, LinearEquiv.mul_apply, h', ih]
  set P : ℚ[X] := ∑ a : Fin p, C (n a) * X ^ (a : ℕ) with hP
  have hPy : aeval T P (γ x0 - x0) = 0 := by
    have hPx : aeval T P x0 = ∑ a, n a • (γ ^ (a : ℕ)) x0 := by
      simp [hP, map_sum, LinearMap.sum_apply, hpow, Module.algebraMap_end_apply]
    have hc : aeval T (P * (X - 1)) x0 = aeval T ((X - 1) * P) x0 := by rw [mul_comm]
    simp only [map_mul, map_sub, aeval_X, map_one, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply] at hc
    rw [show γ x0 - x0 = T x0 - x0 from rfl, map_sub, hc, hPx]
    exact sub_eq_zero.mpr hinv
  have := Fact.mk hp
  have hΦy : aeval T (cyclotomic p ℚ) (γ x0 - x0) = 0 := by
    have h := congrArg (fun q : ℚ[X] => aeval T q x0) (cyclotomic_prime_mul_X_sub_one ℚ p)
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, Module.End.mul_apply,
      LinearMap.sub_apply, Module.End.one_apply, hpow, hγ] at h
    rw [show γ x0 - x0 = T x0 - x0 from rfl, map_sub]
    exact h.trans (sub_eq_zero.mpr rfl)
  have hdvd : cyclotomic p ℚ ∣ P := by
    by_contra hnd
    obtain ⟨u, v, huv⟩ := ((cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd).mpr hnd
    apply hy0
    have h := congrArg (fun q : ℚ[X] => aeval T q (γ x0 - x0)) huv
    simpa only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply, hPy, hΦy, map_zero, add_zero, eq_comm] using h
  obtain ⟨q, hq⟩ := hdvd
  have hcoef : ∀ a : Fin p, P.coeff (a : ℕ) = n a := by
    intro a
    simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact if_neg fun h => hb (Fin.ext h.symm)
    · simp
  have hq0 : q.natDegree = 0 := by
    by_cases hz : q = 0
    · simp [hz]
    have h1 : P.natDegree ≤ p - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [hq, natDegree_mul (cyclotomic_ne_zero _ _) hz, natDegree_cyclotomic,
      Nat.totient_prime hp] at h1
    omega
  have key : ∀ a : Fin p, n a = q.coeff 0 := by
    intro a
    rw [← hcoef a, hq, eq_C_of_natDegree_eq_zero hq0, coeff_mul_C, coeff_C_zero,
      cyclotomic_prime, finsetSum_coeff]
    simp [coeff_X_pow, a.isLt]
  intro a b
  rw [key a, key b]

end ArtinGalois.Data
