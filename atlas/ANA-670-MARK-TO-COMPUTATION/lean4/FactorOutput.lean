namespace ComputationReview.FactorOutput

theorem factor_product_lower (xs : List Nat) (h : ∀ x ∈ xs, 2 ≤ x) :
    2 ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simpa [Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul ha ht

theorem factor_le_product (xs : List Nat) (h : ∀ x ∈ xs, 2 ≤ x) (x : Nat) (hx : x ∈ xs) :
    x ≤ xs.prod := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ v ∈ xs, 2 ≤ v := fun v hv => h v (by simp [hv])
    have hp : 0 < xs.prod := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (factor_product_lower xs ht)
    rcases List.mem_cons.mp hx with heq | htail
    · subst x
      exact Nat.le_mul_of_pos_right a hp
    · exact Nat.le_trans (ih ht htail) (Nat.le_mul_of_pos_left xs.prod (by omega))

/-- A supplied factor list for a b-bit product fits the square output convention. -/
theorem padded_factors_fit (bits : Nat) (xs : List Nat) (h : ∀ x ∈ xs, 2 ≤ x)
    (bound : xs.prod < 2 ^ bits) :
    xs.length < bits ∧ (∀ x ∈ xs, x < 2 ^ (max 128 bits)) ∧
    (xs ++ List.replicate (max 128 bits - xs.length) 0).length = max 128 bits := by
  have len : xs.length < bits := by
    apply Nat.lt_of_not_ge
    intro tooMany
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) tooMany)
      (factor_product_lower xs h)) bound
  have pad := Nat.le_max_right 128 bits
  refine ⟨len, ?_, ?_⟩
  · intro x hx
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (factor_le_product xs h x hx) bound)
      (Nat.pow_le_pow_right (by decide) pad)
  · simp only [List.length_append, List.length_replicate]
    omega

end ComputationReview.FactorOutput
