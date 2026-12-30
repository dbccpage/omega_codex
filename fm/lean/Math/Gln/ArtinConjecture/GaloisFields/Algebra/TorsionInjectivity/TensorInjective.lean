import Gln.ArtinConjecture.GaloisFields.Algebra.TorsionInjectivity.LinearFunctional
import Mathlib.LinearAlgebra.TensorProduct.Basic

set_option autoImplicit false
open Polynomial
open scoped TensorProduct

namespace ArtinGaloisProofs.TorsionRegularSequence

theorem main (p : ℕ) [Fact p.Prime] (Q : Type) [CommRing Q] [Algebra (Polynomial ℤ_[p]) Q]
    (hinj : Function.Injective (algebraMap (Polynomial ℤ_[p]) Q))
    (H2 : ∀ q : Q, (p : Q) * q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) →
      q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q))
    (H3 : ∀ q : Q, (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q Polynomial.X * q = (p : Q) * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) * a + algebraMap _ Q r)
    (M : Type) [AddCommGroup M] [Module (Polynomial ℤ_[p]) M] (k : ℕ)
    (hp : ∀ m : M, (p : Polynomial ℤ_[p]) ^ k • m = 0)
    (hX : ∀ m : M, (Polynomial.X : Polynomial ℤ_[p]) ^ k • m = 0)
    (m : M) (hm : m ⊗ₜ[Polynomial ℤ_[p]] (1 : Q) = 0) : m = 0 := by
  cases k with
  | zero => simpa using hX m
  | succ k =>
  obtain ⟨μ, hμa, hμK, hμC⟩ := exists_mu hinj H2 H3 k
  have hN : ∀ x : M, (p ^ (k + 1)) • x = 0 := by
    intro x
    rw [← Nat.cast_smul_eq_nsmul (Polynomial ℤ_[p]), Nat.cast_pow]
    exact hp x
  letI : Module (ZMod (p ^ (k + 1))) M := AddCommGroup.zmodModule hN
  have hval : ∀ (c : ZMod (p ^ (k + 1))) (x : M), c • x = c.val • x := by
    intro c x
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact Nat.cast_smul_eq_nsmul _ _ _
  have hcomm : ∀ (c : ZMod (p ^ (k + 1))) (a : Polynomial ℤ_[p]) (x : M),
      c • (a • x) = a • (c • x) := by
    intro c a x; rw [hval, hval, smul_comm]
  have hCZ : ∀ (c : ℤ_[p]) (x : M), (C c : Polynomial ℤ_[p]) • x =
      PadicInt.toZModPow (k + 1) c • x := by
    intro c x
    obtain ⟨d, hd⟩ := decomp k c
    rw [hval]
    conv_lhs => rw [hd]
    simp only [map_add, map_mul, map_pow, map_natCast]
    rw [add_smul, mul_smul, hp, smul_zero, zero_add, Nat.cast_smul_eq_nsmul]
  let T : Q → M → M := fun q x => ∑ j ∈ Finset.range (k + 1),
    (X : Polynomial ℤ_[p]) ^ j • (μ (algebraMap (Polynomial ℤ_[p]) Q X ^ (k - j) * q) • x)
  have hTaddq : ∀ q q' x, T (q + q') x = T q x + T q' x := by
    intro q q' x
    simp only [T, mul_add, map_add, add_smul, smul_add, Finset.sum_add_distrib]
  have hTaddx : ∀ q x y, T q (x + y) = T q x + T q y := by
    intro q x y
    simp only [T, smul_add, Finset.sum_add_distrib]
  have hTsmulx : ∀ q (a : Polynomial ℤ_[p]) x, T q (a • x) = a • T q x := by
    intro q a x
    simp only [T, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hcomm, smul_comm]
  have hTX : ∀ q x, T (algebraMap (Polynomial ℤ_[p]) Q X * q) x = (X : Polynomial ℤ_[p]) • T q x := by
    intro q x
    simp only [T]
    rw [Finset.sum_range_succ', Finset.smul_sum, Finset.sum_range_succ]
    have h0 : μ (algebraMap (Polynomial ℤ_[p]) Q X ^ (k - 0) *
        (algebraMap (Polynomial ℤ_[p]) Q X * q)) = 0 := by
      rw [← hμK 0 q]; congr 1; rw [Nat.sub_zero]; ring
    rw [h0, zero_smul, smul_zero, add_zero, smul_smul, ← pow_succ', hX, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [smul_smul, ← pow_succ']
    have e : algebraMap (Polynomial ℤ_[p]) Q X ^ (k - (i + 1)) *
        (algebraMap (Polynomial ℤ_[p]) Q X * q) = algebraMap (Polynomial ℤ_[p]) Q X ^ (k - i) * q := by
      rw [← mul_assoc, ← pow_succ]
      have : k - (i + 1) + 1 = k - i := by omega
      rw [this]
    rw [e]
  have hTC : ∀ (c : ℤ_[p]) q x, T (algebraMap (Polynomial ℤ_[p]) Q (C c) * q) x =
      (C c : Polynomial ℤ_[p]) • T q x := by
    intro c q x
    simp only [T, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm, hμC, mul_smul, ← hCZ, smul_comm]
  have hTmul : ∀ a : Polynomial ℤ_[p], ∀ q x,
      T (algebraMap (Polynomial ℤ_[p]) Q a * q) x = a • T q x := by
    intro a
    induction a using Polynomial.induction_on with
    | C c => exact hTC c
    | add a b ha hb =>
      intro q x
      rw [map_add, add_mul, hTaddq, ha, hb, add_smul]
    | monomial n c ih =>
      intro q x
      have e : algebraMap (Polynomial ℤ_[p]) Q (C c * X ^ (n + 1)) * q =
          algebraMap (Polynomial ℤ_[p]) Q (C c * X ^ n) * (algebraMap (Polynomial ℤ_[p]) Q X * q) := by
        simp only [map_mul, map_pow]; ring
      rw [e, ih, hTX, smul_smul, mul_assoc, ← pow_succ]
  let β : M →ₗ[Polynomial ℤ_[p]] Q →ₗ[Polynomial ℤ_[p]] M :=
    LinearMap.mk₂ (Polynomial ℤ_[p]) (fun x q => T q x)
      (fun x y q => hTaddx q x y) (fun a x q => hTsmulx q a x)
      (fun x q q' => hTaddq q q' x)
      (fun a x q => by rw [Algebra.smul_def]; exact hTmul a q x)
  have key : TensorProduct.lift β (m ⊗ₜ[Polynomial ℤ_[p]] (1 : Q)) = m := by
    rw [TensorProduct.lift.tmul]
    show T 1 m = m
    simp only [T]
    rw [Finset.sum_eq_single 0]
    · rw [mul_one, ← map_pow, hμa, Nat.sub_zero, coeff_X_pow, if_pos rfl, map_one, pow_zero,
        one_smul, one_smul]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [mul_one, ← map_pow, hμa, coeff_X_pow, if_neg (by omega), map_zero, zero_smul, smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  rw [← key, hm, map_zero]

end ArtinGaloisProofs.TorsionRegularSequence
