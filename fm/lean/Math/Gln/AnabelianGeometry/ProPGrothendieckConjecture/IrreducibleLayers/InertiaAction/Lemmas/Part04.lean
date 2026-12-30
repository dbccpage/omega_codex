import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod

noncomputable section
namespace ProPGrothendieck.IR.J2
theorem map_neg_ne_neg_of_additive_defect {A C : Type} [AddCommGroup A] [Field C] [CharZero C] {f : A → C} {j : C} (j0 : j ≠ 0) (f0 : f 0 = 0) (e : ∀ a b, f (a + b) - f a - f b = 0 ∨ f (a + b) - f a - f b = j) {d : A}
    (o : IsOfFinAddOrder d) (z : f d = 0) : f (-d) ≠ -j := fun n => by
  have a : ∀ m : ℕ, ∃ k : ℕ, f (m • d) = k * j := fun m => by
    induction m with
    | zero => exact ⟨0, by simp [f0]⟩
    | succ m h =>
      obtain ⟨k, h⟩ := h
      rw [succ_nsmul]
      exact (e (m • d) d).elim (fun c => ⟨k, by linear_combination c + h + z⟩) fun c => ⟨k + 1, by push_cast; linear_combination c + h + z⟩
  obtain ⟨m, m0, h⟩ := o.exists_nsmul_eq_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 m0
  obtain ⟨k, c⟩ := a m
  rw [eq_neg_of_add_eq_zero_left ((succ_nsmul d m).symm.trans h), n] at c
  exact mul_ne_zero (Nat.cast_add_one_ne_zero k) j0 (by linear_combination -c)
theorem tripodFinalStatement_holds : ProPGrothendieck.IR.J2.TripodFinalStatement := by
  intro A C _ _ _ w j φ u j0 fo φ0 h iu
  have s : ∀ k ∈ ({1, 2} : Set ℕ), ∀ a ≠ 0, φ k 0 a + φ k 2 (-a) = -j ^ k ∧ φ k 1 a + φ k 2 (-a) = -j ^ k ∧ φ k 0 a + φ k 1 (-a) = -j ^ k := fun k m a n => by
    have h1 := (h a 0 (.inl n)).1 k m
    have h2 := (h 0 a (.inr n)).1 k m
    have h3 := (h a (-a) (.inl n)).1 k m
    rw [(h a 0 (.inl n)).2.1 (by simp), φ0, sub_zero] at h1
    rw [(h 0 a (.inr n)).2.1 (by simp), φ0, neg_zero, zero_sub] at h2
    rw [(h a (-a) (.inl n)).2.1 (by simp), sub_self, φ0] at h3
    exact ⟨by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩
  have n1 : ∀ k ∈ ({1, 2} : Set ℕ), ∀ a ≠ 0, φ k 0 a + φ k 0 (-a) = -j ^ k := fun k m a n => by
    linear_combination (s k m a n).2.2 + (s k m _ (neg_ne_zero.2 n)).1 - (s k m _ (neg_ne_zero.2 n)).2.1
  have g : ∀ k ∈ ({1, 2} : Set ℕ), ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → φ k 0 (a + b) - φ k 0 a - φ k 0 b = j ^ k - w a b ^ k := fun k m a b x y z => by
    have := (h a b (.inl x)).1 k m
    rw [← neg_add'] at this
    linear_combination this + (s k m _ z).1 + (s k m b y).2.1 - (s k m b y).1
  have m1 : 1 ∈ ({1, 2} : Set ℕ) := .inl rfl
  have m2 : 2 ∈ ({1, 2} : Set ℕ) := .inr rfl
  have u0 : ∀ {a}, a ≠ 0 → u a ≠ 0 := (map_ne_zero_iff u iu).2
  have e : ∀ a b, (φ 1 0 (a + b) - φ 1 0 a - φ 1 0 b = 0 ∨ φ 1 0 (a + b) - φ 1 0 a - φ 1 0 b = j) ∧ φ 1 0 (u (a + b)) - φ 1 0 (a + b) = φ 1 0 (u a) - φ 1 0 a + (φ 1 0 (u b) - φ 1 0 b) := fun a b => by
    obtain rfl | x := eq_or_ne a 0
    · simp [φ0]
    obtain rfl | y := eq_or_ne b 0
    · simp [φ0]
    obtain z | z := eq_or_ne (a + b) 0
    · obtain rfl := eq_neg_of_add_eq_zero_right z
      rw [z, map_zero, φ0, map_neg]
      exact ⟨.inr (by linear_combination -n1 1 m1 a x), by linear_combination n1 1 m1 a x - n1 1 m1 _ (u0 x)⟩
    have g1 := g 1 m1 _ _ (u0 x) (u0 y) (map_add u a b ▸ u0 z)
    have g2 := g 2 m2 _ _ (neg_ne_zero.2 x) (neg_ne_zero.2 y) (neg_add a b ▸ neg_ne_zero.2 z)
    rw [(h a b (.inl x)).2.2.2, ← map_add] at g1
    rw [← neg_add, eq_sub_of_add_eq' ((h a b (.inl x)).2.2.1 x y z)] at g2
    refine ⟨?_, by linear_combination g1 - g 1 m1 a b x y z⟩
    rw [g 1 m1 a b x y z, pow_one, pow_one, sub_eq_self, ← mul_eq_zero]
    linear_combination (-1 / 2) * (g2 + g 2 m2 a b x y z - n1 2 m2 _ z + n1 2 m2 a x + n1 2 m2 b y)
  intro a
  have t : φ 1 0 (u a) - φ 1 0 a = 0 := ((AddMonoidHom.mk' (fun a => φ 1 0 (u a) - φ 1 0 a) fun a b => (e a b).2).isOfFinAddOrder (fo a)).eq_zero'
  by_contra n
  replace n := sub_ne_zero.2 n
  have c := (e a (u a - a)).1
  have q := n1 1 m1 _ n
  rw [add_sub_cancel] at c
  obtain c | c := c
  · exact map_neg_ne_neg_of_additive_defect j0 (φ0 1 0) (fun a b => (e a b).1) (fo (u a - a)) (by linear_combination t - c) (by linear_combination q - t + c)
  · exact map_neg_ne_neg_of_additive_defect j0 (φ0 1 0) (fun a b => (e a b).1) (fo (-(u a - a))) (by linear_combination q - t + c) (by rw [neg_neg]; linear_combination t - c)
end ProPGrothendieck.IR.J2
