import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def isPPowerRootOfUnity (u : ℂ_[p]) : Prop := ∃ m : ℕ, u ^ p ^ m = 1
variable {p}

theorem isPPowerRootOfUnity_one : isPPowerRootOfUnity p 1 := ⟨0, by simp⟩
theorem pow_prime_pow_eq_one_of_le {u : ℂ_[p]} {m m' : ℕ} (h : u ^ p ^ m = 1) (hm : m ≤ m') : u ^ p ^ m' = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul, h, one_pow]
theorem isPPowerRootOfUnity_mul {u v : ℂ_[p]} (hu : isPPowerRootOfUnity p u) (hv : isPPowerRootOfUnity p v) : isPPowerRootOfUnity p (u * v) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  exact ⟨max a b, by rw [mul_pow, pow_prime_pow_eq_one_of_le ha (le_max_left a b), pow_prime_pow_eq_one_of_le hb (le_max_right a b), one_mul]⟩
theorem isPPowerRootOfUnity_inv {u : ℂ_[p]} (hu : isPPowerRootOfUnity p u) : isPPowerRootOfUnity p u⁻¹ := by
  obtain ⟨a, ha⟩ := hu
  exact ⟨a, by rw [inv_pow, ha, inv_one]⟩
theorem isPPowerRootOfUnity_pow {u : ℂ_[p]} (hu : isPPowerRootOfUnity p u) (j : ℕ) : isPPowerRootOfUnity p (u ^ j) := by
  obtain ⟨a, ha⟩ := hu
  exact ⟨a, by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]⟩
theorem ne_zero_of_isPPowerRootOfUnity {u : ℂ_[p]} (hu : isPPowerRootOfUnity p u) : u ≠ 0 := by
  obtain ⟨a, ha⟩ := hu
  rintro rfl
  rw [zero_pow (pow_pos (Fact.out : p.Prime).pos a).ne'] at ha
  exact zero_ne_one ha

def threePointTuple {n : ℕ} (a b c : Fin n) (u v w : ℂ_[p]) (d : Fin n) : ℂ_[p] :=
  (if d = a then u else 1) * (if d = b then v else 1) * (if d = c then w else 1)

theorem T_z_of_three_points {n : ℕ} (a b c : Fin n) {u v w : ℂ_[p]} (hu : isPPowerRootOfUnity p u) (hv : isPPowerRootOfUnity p v) (hw : isPPowerRootOfUnity p w)
    (d : Fin n) : isPPowerRootOfUnity p (threePointTuple a b c u v w d) := by
  unfold threePointTuple
  refine isPPowerRootOfUnity_mul (isPPowerRootOfUnity_mul ?_ ?_) ?_ <;> split_ifs <;> first | assumption | exact isPPowerRootOfUnity_one
theorem prod_threePointTuple {n : ℕ} (a b c : Fin n) (u v w : ℂ_[p]) : ∏ d, threePointTuple a b c u v w d = u * v * w := by
  simp only [threePointTuple, Finset.prod_mul_distrib]
  simp
theorem sum_apply_threePointTuple {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u v w : ℂ_[p])
    (f : Fin n → ℂ_[p] → ℂ_[p]) (hf : ∀ d, f d 1 = 0) :
    ∑ d, f d (threePointTuple a b c u v w d) = f a u + f b v + f c w := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset (Fin n)))]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    simp [threePointTuple, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]
  · intro d _ hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    simp [threePointTuple, hd.1, hd.2.1, hd.2.2, hf]

theorem exists_ne_ne_of_three_le₂ {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) : ∃ c, a ≠ c ∧ b ≠ c := by
  by_contra h
  push Not at h
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := fun d _ => by
    by_cases hd : a = d
    · simp [hd]
    · simp [h d hd]
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_le_two (a := a) (b := b)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem apply_eq_of_add_inv_const {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℂ_[p] → ℂ_[p]) (u k : ℂ_[p])
    (h : ∀ a b, a ≠ b → f a u + f b u⁻¹ = k) (a b : Fin n) : f a u = f b u := by
  obtain ⟨c, hac, hbc⟩ := exists_ne_ne_of_three_le₂ hn a b
  linear_combination h a c hac - h b c hbc

theorem eq_zero_of_sum_eq_zero_on_roots_of_unity {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℂ_[p] → ℂ_[p]) (hf : ∀ d, f d 1 = 0)
    (h : ∀ z : Fin n → ℂ_[p], (∀ d, isPPowerRootOfUnity p (z d)) → ∏ d, z d = 1 → ∑ d, f d (z d) = 0)
    (a : Fin n) {u : ℂ_[p]} (hu : isPPowerRootOfUnity p u) : f a u = 0 := by
  have h3 : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → ∀ u v : ℂ_[p], isPPowerRootOfUnity p u → isPPowerRootOfUnity p v →
      f a u + f b v + f c (u * v)⁻¹ = 0 := fun a b c hab hac hbc u v hu hv => by
    rw [← sum_apply_threePointTuple hab hac hbc u v _ f hf]
    refine h _ (T_z_of_three_points a b c hu hv (isPPowerRootOfUnity_inv (isPPowerRootOfUnity_mul hu hv))) ?_
    rw [prod_threePointTuple, mul_inv_cancel₀ (ne_zero_of_isPPowerRootOfUnity (isPPowerRootOfUnity_mul hu hv))]
  have h2 : ∀ u, isPPowerRootOfUnity p u → ∀ a b : Fin n, a ≠ b → f a u + f b u⁻¹ = 0 := fun u hu a b hab => by
    obtain ⟨c, hac, hbc⟩ := exists_ne_ne_of_three_le₂ hn a b
    have := h3 a c b hac hab hbc.symm u 1 hu isPPowerRootOfUnity_one
    rwa [hf, add_zero, mul_one] at this
  obtain ⟨b, hab, -⟩ := exists_ne_ne_of_three_le₂ hn a a
  obtain ⟨c, hac, hbc⟩ := exists_ne_ne_of_three_le₂ hn a b
  have hadd : ∀ u v, isPPowerRootOfUnity p u → isPPowerRootOfUnity p v → f a (u * v) = f a u + f a v := fun u v hu hv => by
    have e1 := h3 a b c hab hac hbc u v hu hv
    have e2 := h2 _ (isPPowerRootOfUnity_mul hu hv) a c hac
    have e3 := apply_eq_of_add_inv_const hn f v 0 (h2 v hv) a b
    linear_combination e2 - e1 - e3
  have hpow : ∀ j : ℕ, f a (u ^ j) = j * f a u := fun j => by
    induction j with
    | zero => simp [hf]
    | succ j ih => rw [pow_succ, hadd _ _ (isPPowerRootOfUnity_pow hu j) hu, ih]; push_cast; ring
  obtain ⟨m, hm⟩ := hu
  have := hpow (p ^ m)
  rw [hm, hf] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 (pow_pos (Fact.out : p.Prime).pos m).ne')

end
end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
