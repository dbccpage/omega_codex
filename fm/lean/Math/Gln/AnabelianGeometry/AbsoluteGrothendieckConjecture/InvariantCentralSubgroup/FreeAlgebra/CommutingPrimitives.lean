import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FreeAlgebra.HomogeneousPairs

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
open Polynomial TensorProduct
variable (l : ℕ) [Fact l.Prime]

theorem le_of_one_add_X_pow_pow_eq {F : Type} [Field F] {A B i j : ℕ} (hA : 0 < A) (hi : (i : F) ≠ 0)
    (h : (1 + X ^ A : F[X]) ^ i = (1 + X ^ B) ^ j) : B ≤ A := by
  by_contra hlt
  have hB : A < B := Nat.lt_of_not_le hlt
  have e1 : (1 + X ^ A : F[X]) ^ i = expand F A ((1 + X) ^ i) := by simp
  have e2 : (1 + X ^ B : F[X]) ^ j = expand F B ((1 + X) ^ j) := by simp
  have h1 := congrArg (fun f : F[X] => f.coeff A) h
  simp only [e1, e2] at h1
  rw [coeff_expand hA, coeff_expand (hA.trans hB), if_pos dvd_rfl,
    if_neg (Nat.not_dvd_of_pos_of_lt hA hB), Nat.div_self hA, coeff_one_add_X_pow,
    Nat.choose_one_right] at h1
  exact hi h1

theorem eq_mul_prime_pow_of_one_add_X_pow_pow_eq {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (h : (1 + X ^ p : (ZMod l)[X]) ^ q = (1 + X ^ q) ^ p) : ∃ c : ℕ, q = p * l ^ c := by
  have hl : l.Prime := Fact.out
  have hq : 0 < q := hp.trans_le hpq
  obtain ⟨a, q', hq', e1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq.ne' l hl.ne_one
  obtain ⟨b, p', hp', e2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hp.ne' l hl.ne_one
  have f1 : (1 + X ^ p : (ZMod l)[X]) ^ q = (1 + X ^ (p * l ^ a)) ^ q' := by
    conv_lhs => rw [e1]
    rw [pow_mul, add_pow_char_pow, one_pow, ← pow_mul]
  have f2 : (1 + X ^ q : (ZMod l)[X]) ^ p = (1 + X ^ (q * l ^ b)) ^ p' := by
    conv_lhs => rw [e2]
    rw [pow_mul, add_pow_char_pow, one_pow, ← pow_mul]
  rw [f1, f2] at h
  have g1 := le_of_one_add_X_pow_pow_eq (Nat.mul_pos hp (pow_pos hl.pos a))
    (by rwa [Ne, ZMod.natCast_eq_zero_iff]) h
  have g2 := le_of_one_add_X_pow_pow_eq (Nat.mul_pos hq (pow_pos hl.pos b))
    (by rwa [Ne, ZMod.natCast_eq_zero_iff]) h.symm
  have g : p * l ^ a = q * l ^ b := le_antisymm g2 g1
  have hab : b ≤ a := by
    have h1 : p * l ^ b ≤ p * l ^ a := by rw [g]; exact Nat.mul_le_mul_right _ hpq
    exact (Nat.pow_le_pow_iff_right hl.one_lt).mp (Nat.le_of_mul_le_mul_left h1 hp)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  refine ⟨c, Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos b) ?_⟩
  rw [← g]; ring

variable {Y : Type} (wt : Y → ℕ)

theorem aeval_injective_of_homogeneous {k : ℕ} (hk : 1 ≤ k) {z : T l Y} (hz : z ∈ HomogeneousSubmodule₂ l wt k) (hz0 : z ≠ 0) :
    Function.Injective (aeval z : (ZMod l)[X] →ₐ[ZMod l] T l Y) := by
  rw [← transcendental_iff_injective]
  intro ha
  have hi : IsIntegral (ZMod l) z := ha.isIntegral
  refine hz0 ((minpoly.coeff_zero_eq_zero hi).mp ?_)
  have h1 := congrArg (FreeAlgebra.algebraMapInv : T l Y →ₐ[ZMod l] ZMod l)
    (minpoly.aeval (ZMod l) z)
  rw [← aeval_algHom_apply, algebraMapInv_eq_zero_of_homogeneous l wt hk hz, map_zero] at h1
  rw [coeff_zero_eq_eval_zero, ← coe_aeval_eq_eval]
  exact h1

theorem primitive_of_primitive_smul {α : ZMod l} (hα : α ≠ 0) {a : T l Y} (h : Prim l (α • a)) : Prim l a := by
  unfold Prim at h ⊢
  rw [map_smul, ← smul_tmul', tmul_smul, ← smul_add] at h
  exact smul_right_injective _ hα h

theorem one_add_X_pow_pow_eq_of_primitive_pow {k : ℕ} (hk : 1 ≤ k) {z : T l Y} (hz : z ∈ HomogeneousSubmodule₂ l wt k) (hz0 : z ≠ 0)
    {p q : ℕ} (hp : Prim l (z ^ p)) (hq : Prim l (z ^ q)) :
    (1 + X ^ p : (ZMod l)[X]) ^ q = (1 + X ^ q) ^ p := by
  have hinj := aeval_injective_of_homogeneous l wt hk hz hz0
  have h1 : Function.Injective (Algebra.TensorProduct.map
      (aeval z : (ZMod l)[X] →ₐ[ZMod l] T l Y) (aeval z : (ZMod l)[X] →ₐ[ZMod l] T l Y)) :=
    TensorProduct.map_injective_of_flat_flat
      (aeval z : (ZMod l)[X] →ₐ[ZMod l] T l Y).toLinearMap
      (aeval z : (ZMod l)[X] →ₐ[ZMod l] T l Y).toLinearMap hinj hinj
  have h2 : ((X ^ p : (ZMod l)[X]) ⊗ₜ[ZMod l] (1 : (ZMod l)[X]) +
        (1 : (ZMod l)[X]) ⊗ₜ[ZMod l] (X ^ p : (ZMod l)[X])) ^ q =
      ((X ^ q : (ZMod l)[X]) ⊗ₜ[ZMod l] (1 : (ZMod l)[X]) +
        (1 : (ZMod l)[X]) ⊗ₜ[ZMod l] (X ^ q : (ZMod l)[X])) ^ p := by
    apply h1
    simp only [map_pow, map_add, Algebra.TensorProduct.map_tmul, map_one, aeval_X]
    unfold Prim at hp hq
    rw [← hp, ← hq, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have h3 := congrArg (Algebra.TensorProduct.productMap
    (aeval (1 : (ZMod l)[X]) : (ZMod l)[X] →ₐ[ZMod l] (ZMod l)[X])
    (AlgHom.id (ZMod l) (ZMod l)[X])) h2
  simpa only [map_pow, map_add, Algebra.TensorProduct.productMap_apply_tmul, map_one, aeval_X,
    one_pow, mul_one, one_mul, AlgHom.id_apply] using h3

end

theorem commutingPrimitiveHomogeneous_holds (l : ℕ) [Fact l.Prime] : CommutingPrimitiveHomogeneous l := by
  intro Y wt hw m n u v hm hmn hu hv hu0 hv0 pu pv huv
  rcases homogeneousPairFreeOrPowers_holds l Y wt hw m n u v hm (hm.trans hmn) hu hv hu0 hv0 with
    hf | ⟨k, p, q, z, α, β, hk, hz, rfl, rfl, rfl, rfl⟩
  · exact absurd huv (isFreePair_mul_ne_mul l hf)
  have hp : 0 < p := Nat.pos_of_mul_pos_left hm
  have hpq : p ≤ q := Nat.le_of_mul_le_mul_left hmn hk
  have hα : α ≠ 0 := by rintro rfl; exact hu0 (zero_smul _ _)
  have hβ : β ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
  have hz0 : z ≠ 0 := by rintro rfl; exact hu0 (by rw [zero_pow hp.ne', smul_zero])
  obtain ⟨c, rfl⟩ := eq_mul_prime_pow_of_one_add_X_pow_pow_eq l hp hpq
    (one_add_X_pow_pow_eq_of_primitive_pow l wt hk hz hz0 (primitive_of_primitive_smul l hα pu) (primitive_of_primitive_smul l hβ pv))
  refine ⟨c, β * (α ^ l ^ c)⁻¹, by rw [mul_assoc], ?_⟩
  rw [smul_pow, smul_smul, ← pow_mul, inv_mul_cancel_right₀ (pow_ne_zero _ hα)]

end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
