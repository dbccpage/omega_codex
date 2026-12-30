import Mathlib
noncomputable section
namespace ArtinSoluble.L.Blk.Tate

section
variable {V : Type} [SeminormedAddCommGroup V] [IsUltrametricDist V] {x y : V} {c : ℝ}
theorem norm_add_le_of_le_of_le₃ (h : ‖x‖ ≤ c) (k : ‖y‖ ≤ c) : ‖x + y‖ ≤ c := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem usub (h : ‖x‖ ≤ c) (k : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := sub_eq_add_neg x y ▸ norm_add_le_of_le_of_le₃ h (by simpa)
theorem norm_sum_le_of_forall_le₄ {ι : Type} {s : Finset ι} {f : ι → V} (h : ∀ i, ‖f i‖ ≤ c) (c0 : 0 ≤ c := by positivity) : ‖∑ i ∈ s, f i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg c0 fun i _ => h i
omit [IsUltrametricDist V] in
theorem ueq (h : ‖x‖ ≤ c) (e : x = y) : ‖y‖ ≤ c := e ▸ h
end

variable {p : ℕ} [Fact p.Prime] {B : Type} [NormedCommRing B] [IsUltrametricDist B] {C η : ℝ} {a b : B}

omit [IsUltrametricDist B] in
theorem umul (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ C) : ‖a * b‖ ≤ C := (norm_mul_le_of_le h k).trans_eq (one_mul _)

omit [IsUltrametricDist B] in
theorem upow (h : ‖a‖ ≤ 1) (n : ℕ) (k : ‖b‖ ≤ C) : ‖a ^ n * b‖ ≤ C := by
  induction n with
  | zero => simpa
  | succ n ih => exact ueq (umul h ih) (by ring)

theorem pow_sub_one_le (h : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n - 1‖ ≤ ‖a - 1‖ := by
  rw [← geom_sum_mul, Finset.sum_mul]; exact norm_sum_le_of_forall_le₄ fun i => upow h i le_rfl

theorem exists_phi (Z : ℚ_[p] → B) (add : ∀ x y, Z (x + y) = Z x * Z y) (z1 : ∀ x, ‖Z x‖ ≤ 1) {ε : ℚ_[p]} (e1 : ‖ε‖ ≤ 1) {ϑ : B} (t1 : ‖ϑ‖ ≤ 1)
    (C1 : 1 ≤ C) (sm : ∀ y, ‖y‖ ≤ ‖ε - 1‖ → ‖Z y - 1‖ ≤ η) (K : ℚ_[p] → ℕ) (K1 : ∀ x y, ‖y‖ ≤ 1 → K (x + y) = K x) (K2 : ∀ x, K (ε * x) = K x)
    (K3 : ∀ x, K x ≠ 0 → ‖(ε ^ K x - 1) * x‖ ≤ 1 ∧ ∃ v, v * (ϑ ^ K x * Z ((ε ^ K x - 1) * x) - 1) = 1 ∧ ‖v‖ ≤ C) :
    ∃ φ : ℚ_[p] → B, ∀ x, ‖φ x‖ ≤ C ∧ (∀ (g : B →+* B) (a : ℚ_[p]), g ϑ = ϑ → (∀ y, g (Z y) = Z (a * y)) → K (a * x) = K x → g (φ x) = φ (a * x)) ∧
      (∀ y, ‖y‖ ≤ 1 → ‖φ (x + y) - Z y * φ x‖ ≤ C ^ 2 * η) ∧ ‖ϑ * φ (ε * x) - φ x + (if K x = 0 then Z x else 0) - Z x‖ ≤ C ^ 2 * η := by
  have e0 : 0 ≤ η := (norm_nonneg _).trans (sm _ le_rfl)
  choose! K3 v v1 v2 using K3
  let S (k : ℕ) (x : ℚ_[p]) := ∑ l ∈ Finset.range k, ϑ ^ l * Z (ε ^ l * x)
  have S1 (k x) : ‖S k x‖ ≤ 1 := norm_sum_le_of_forall_le₄ fun l => upow t1 l (z1 _)
  have near {x y : ℚ_[p]} (h : ‖x - y‖ ≤ ‖ε - 1‖) : ‖Z x - Z y‖ ≤ η := ueq (umul (z1 y) (sm _ h)) (by rw [mul_sub_one, ← add, add_sub_cancel])
  refine ⟨fun x => S (K x) x * v x, fun x => ?_⟩
  by_cases h : K x = 0
  · have : 0 ≤ C ^ 2 * η := by positivity
    simp +contextual [S, K1, K2, h, this, zero_le_one.trans C1]
  have vv {y} (e : K y = K x) (k : ‖(ε ^ K x - 1) * (y - x)‖ ≤ ‖ε - 1‖) : ‖v y - v x‖ ≤ C ^ 2 * η := by
    have a := v1 y (e ▸ h)
    rw [e] at a
    rw [mul_sub] at k
    rw [sq, norm_sub_rev]
    exact ueq (norm_mul_le_of_le (norm_mul_le_of_le (v2 y (e ▸ h)) (v2 x h)) (upow t1 (K x) (near k))) (by linear_combination v x * a - v y * v1 x h)
  refine ⟨umul (S1 _ _) (v2 x h), fun g a g1 g2 e => ?_, fun y hy => ?_, ?_⟩
  · have b := congrArg g (v1 x h)
    simp only [map_mul, map_sub, map_pow, map_one, g1, g2, mul_left_comm a, S, map_sum, e] at b ⊢
    rw [left_inv_eq_right_inv (c := v (a * x)) b (by rw [mul_comm, ← e, v1 _ (e ▸ h)])]
  · have a : ‖S (K x) (x + y) - Z y * S (K x) x‖ ≤ η := by
      simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_left_comm (Z y), ← add, ← mul_sub]
      exact norm_sum_le_of_forall_le₄ fun l => upow t1 l (near (ueq (umul hy (pow_sub_one_le e1 l)) (by ring)))
    exact ueq (norm_add_le_of_le_of_le₃ (umul (S1 (K x) (x + y)) (vv (K1 x y hy) (ueq (umul hy (pow_sub_one_le e1 (K x))) (by ring))))
      (norm_mul_le_of_le ((v2 x h).trans (le_self_pow₀ C1 two_ne_zero)) a)) (by simp only [K1 x y hy]; ring)
  · have a : ϑ * S (K x) (ε * x) - S (K x) x = ϑ ^ K x * (Z ((ε ^ K x - 1) * x) * Z x) - Z x := by
      simpa [S, Finset.mul_sum, pow_succ' ϑ, pow_succ ε, mul_assoc, ← add, sub_mul] using Finset.sum_range_sub (fun l => ϑ ^ l * Z (ε ^ l * x)) (K x)
    refine ueq (umul t1 (umul (S1 (K x) (ε * x)) (vv (K2 x) (ueq (umul (b := ε - 1) (K3 x h) le_rfl) (by ring))))) ?_
    simp only [K2, if_neg h]
    linear_combination -v x * a - Z x * v1 x h

end ArtinSoluble.L.Blk.Tate
