import Mathlib
namespace ArtinAllFields.Tr
open Polynomial Finset

variable {H : Type} [Group H] {g t : H}

theorem exists_polyHom (ht : ∀ i : ℕ, Commute t (g ^ i * t * (g ^ i)⁻¹)) :
    ∃ e : AddChar ℤ[X] H, e 1 = t ∧ ∀ f, g * e f = e (X * f) * g := by
  let c : ℕ → H := fun i => g ^ i * t * (g ^ i)⁻¹
  have h₀ : ∀ i k, Commute (c i) (c (i + k)) := fun i k => by
    convert (ht k).conj (g ^ i) using 1; simp only [c, pow_add, mul_inv_rev, mul_assoc]
  have hc : ∀ i j, Commute (c i) (c j) := fun i j => by
    rcases le_total i j with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exacts [h₀ _ _, (h₀ _ _).symm]
  let S := Subgroup.closure (Set.range c)
  have : IsMulCommutative S := Subgroup.isMulCommutative_closure (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hc i j)
  let _ : CommGroup S := { mul_comm := this.is_comm.comm }
  let l : ℤ[X] →ₗ[ℤ] Additive S := lsum fun i => LinearMap.toSpanSingleton ℤ _ (.ofMul ⟨c i, Subgroup.subset_closure ⟨i, rfl⟩⟩)
  let e : AddChar ℤ[X] H := ⟨fun f => (l f).toMul.1, by simp, by simp⟩
  have he : ∀ i a, e (monomial i a) = c i ^ a := fun i a => by simp [e, l]
  refine ⟨e, by simpa [c] using he 0 1, fun f => ?_⟩
  induction f using Polynomial.induction_on' with
  | add f f' h h' => rw [mul_add, e.map_add_eq_mul, e.map_add_eq_mul]; exact SemiconjBy.mul_right h h'
  | monomial i a => rw [X_mul_monomial, he, he]; exact SemiconjBy.zpow_right (by simp only [SemiconjBy, c]; group) a

theorem wreath_facts {p r : ℕ} (hg : g ^ (r * p) = 1) (ht : ∀ i : ℕ, Commute t (g ^ i * t * (g ^ i)⁻¹)) :
    Commute g ((t * g) ^ (r * p)) ∧ Commute t ((t * g) ^ (r * p)) ∧ (∀ i : ℕ, (t ^ i * g) ^ (r * p) = ((t * g) ^ (r * p)) ^ i) ∧
      (g * (t * g ^ p) ^ r) ^ p = (t * g) ^ (r * p) * g ^ p ∧
      ∃ u, Commute u ((t * g) ^ (r * p)) ∧ SemiconjBy u (g * (t * g ^ p) ^ r) (t ^ r * g) := by
  obtain ⟨e, rfl, he⟩ := exists_polyHom ht
  have comm : ∀ f f', Commute (e f) (e f') := fun f f' => by
    rw [commute_iff_eq, ← e.map_add_eq_mul, add_comm, e.map_add_eq_mul]
  have h₁ : ∀ (k : ℕ) f, g ^ k * e f = e (X ^ k * f) * g ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k h => intro f; rw [pow_succ, mul_assoc, he, ← mul_assoc, h, pow_succ X, mul_assoc, mul_assoc]
  have h₂ : ∀ (k j : ℕ) f, (e f * g ^ k) ^ j = e ((∑ i ∈ range j, (X ^ k) ^ i) * f) * g ^ (k * j) := fun k j f => by
    induction j with
    | zero => simp
    | succ j h =>
      rw [pow_succ, h, mul_assoc, ← mul_assoc (g ^ _), h₁, sum_range_succ, add_mul, e.map_add_eq_mul, Nat.mul_succ, pow_add, pow_mul X]
      simp only [mul_assoc]
  have h₃ := h₂ 1
  simp only [pow_one, one_mul] at h₃
  have hm : e (X ^ (r * p)) = e 1 := by simpa [hg] using (h₁ (r * p) 1).symm
  have hN : e (X * ∑ i ∈ range (r * p), X ^ i) = e (∑ i ∈ range (r * p), X ^ i) := by
    apply mul_right_cancel (b := e 1)
    rw [← e.map_add_eq_mul, ← geom_sum_succ, sum_range_succ, e.map_add_eq_mul, hm]
  rw [h₂ p r, h₃ (r * p), mul_comm p r, hg]
  simp only [mul_one]
  refine ⟨by rw [commute_iff_eq, he, hN], comm _ _, fun i => ?_, ?_, ?_⟩
  · rw [← e.map_nsmul_eq_pow, ← e.map_nsmul_eq_pow, h₃, hg, mul_one, mul_smul_comm, mul_one]
  · rw [he, h₃, ← hN, mul_left_comm]
    congr 3
    apply mul_right_cancel₀ (X_sub_C_ne_zero (1 : ℤ))
    rw [C_1, geom_sum_mul, mul_right_comm, geom_sum_mul, mul_geom_sum, ← pow_mul']
  · obtain ⟨w, hw⟩ : X - C 1 ∣ X * ∑ i ∈ range r, (X ^ p) ^ i - (r : ℤ[X]) := dvd_iff_isRoot.2 (by simp [eval_finset_sum])
    refine ⟨e w, comm _ _, ?_⟩
    rw [SemiconjBy, mul_assoc, he, he, ← mul_assoc, ← mul_assoc, ← e.map_nsmul_eq_pow, ← e.map_add_eq_mul, ← e.map_add_eq_mul]
    congr 2
    rw [C_1] at hw
    linear_combination hw

theorem exists_cycHom {m : ℕ} (hg : g ^ m = 1) : ∃ s : Multiplicative (ZMod m) →* H, s (.ofAdd 1) = g := by
  refine ⟨AddMonoidHom.toMultiplicativeLeft (ZMod.lift m ⟨zmultiplesHom _ (Additive.ofMul g), by simp [← ofMul_pow, hg]⟩), ?_⟩
  rw [AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, ← Int.cast_one, ZMod.lift_coe]
  simp

end ArtinAllFields.Tr
