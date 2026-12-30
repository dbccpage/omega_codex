import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.RootsOfUnityFunctions

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_intCast_eq_one_of_not_dvd (i : ℤ) (hi : ¬ (p : ℤ) ∣ i) : ‖(i : ℂ_[p])‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) i, norm_algebraMap']
  exact le_antisymm (Padic.norm_int_le_one i) (not_lt.1 fun h => hi ((Padic.norm_intCast_lt_one_iff).1 h))
theorem norm_prime_padicComplex₈ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

structure weightFunctionRelations (g : ℂ_[p] → ℂ_[p]) : Prop where
  one : g 1 = 0
  two : ∀ u, isPPowerRootOfUnity p u → u ≠ 1 → g u + g u⁻¹ = -1
  three : ∀ u v, isPPowerRootOfUnity p u → isPPowerRootOfUnity p v → u * v ≠ 1 → ∃ k : ℤ, 0 ≤ k ∧ k ≤ 1 ∧ g (u * v) = g u + g v + k

theorem weightFunctionRelations.add {g : ℂ_[p] → ℂ_[p]} (h : weightFunctionRelations g) {u v : ℂ_[p]} (hu : isPPowerRootOfUnity p u) (hv : isPPowerRootOfUnity p v) :
    ∃ k : ℤ, g (u * v) = g u + g v + k := by
  by_cases huv : u * v = 1
  · by_cases h1 : u = 1
    · exact ⟨0, by simp [h1, h.one]⟩
    · refine ⟨1, ?_⟩
      rw [huv, h.one, eq_inv_of_mul_eq_one_right huv, h.two u hu h1]
      simp
  · obtain ⟨k, -, -, hk⟩ := h.three u v hu hv huv
    exact ⟨k, hk⟩

theorem weightFunctionRelations.pow {g : ℂ_[p] → ℂ_[p]} (h : weightFunctionRelations g) {u : ℂ_[p]} (hu : isPPowerRootOfUnity p u) (j : ℕ) :
    ∃ k : ℤ, g (u ^ j) = j * g u + k := by
  induction j with
  | zero => exact ⟨0, by simp [h.one]⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := h.add (isPPowerRootOfUnity_pow hu j) hu
    exact ⟨k + k', by rw [pow_succ, hk', hk]; push_cast; ring⟩

theorem weightFunctionRelations.prime {g : ℂ_[p] → ℂ_[p]} (h : weightFunctionRelations g) {u : ℂ_[p]} (hu : IsPrimitiveRoot u p) :
    ∃ i : ℤ, 0 < i ∧ i < p ∧ (p : ℂ_[p]) * g u = -i := by
  have hp := (Fact.out : p.Prime).two_le
  have hT : isPPowerRootOfUnity p u := ⟨1, by rw [pow_one, hu.pow_eq_one]⟩
  have hj : ∀ j : ℕ, j + 1 < p → ∃ k : ℤ, 0 ≤ k ∧ k ≤ j ∧ g (u ^ (j + 1)) = (j + 1) * g u + k := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, le_rfl, le_rfl, by simp⟩
    | succ j ih =>
      intro hlt
      obtain ⟨k, h0, h1, hk⟩ := ih (by omega)
      obtain ⟨k', h0', h1', hk'⟩ := h.three _ u (isPPowerRootOfUnity_pow hT (j + 1)) hT
        (by rw [← pow_succ]; exact hu.pow_ne_one_of_pos_of_lt (by omega) hlt)
      exact ⟨k + k', by omega, by push_cast; omega, by rw [pow_succ, hk', hk]; push_cast; ring⟩
  obtain ⟨j, hjp⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
  obtain ⟨k, h0, h1, hk⟩ := hj j (by omega)
  have hinv : u ^ (j + 1) = u⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show j + 1 + 1 = p by omega, hu.pow_eq_one]
  have h2 := h.two u hT (hu.ne_one (by omega))
  have hpc : (p : ℂ_[p]) = j + 2 := by exact_mod_cast congrArg (Nat.cast : ℕ → ℂ_[p]) hjp
  refine ⟨k + 1, by omega, by omega, ?_⟩
  rw [hinv] at hk
  rw [hpc]
  push_cast
  linear_combination h2 - hk

theorem weightFunctionRelations.nrm {g : ℂ_[p] → ℂ_[p]} (h : weightFunctionRelations g) {u : ℂ_[p]} {ν : ℕ} (hν : 0 < ν)
    (hu : IsPrimitiveRoot u (p ^ ν)) (k : ℤ) : ‖g u + k‖ = (p : ℝ) ^ ν := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + 1 := ⟨ν - 1, by omega⟩
  have hη : IsPrimitiveRoot (u ^ p ^ μ) p := hu.pow (pow_pos hp _) (pow_succ p μ)
  obtain ⟨i, hi0, hip, hi⟩ := h.prime hη
  obtain ⟨k', hk'⟩ := h.pow ⟨_, hu.pow_eq_one⟩ (p ^ μ)
  have e : (p : ℂ_[p]) ^ (μ + 1) * (g u + k) = ((-i + p * (p ^ μ * k - k') : ℤ) : ℂ_[p]) := by
    rw [hk'] at hi
    push_cast at hi ⊢
    linear_combination hi
  have hn := congrArg norm e
  rw [norm_intCast_eq_one_of_not_dvd _ (fun hd => by
    have h1 : (p : ℤ) ∣ i := (dvd_neg).1 ((dvd_add_left (dvd_mul_right _ _)).1 hd)
    exact absurd (Int.le_of_dvd hi0 h1) (by omega)), norm_mul, norm_pow, norm_prime_padicComplex₈, inv_pow] at hn
  have hp' : (0 : ℝ) < (p : ℝ) ^ (μ + 1) := pow_pos (by exact_mod_cast hp) _
  field_simp at hn
  exact hn

theorem weightFunctionRelations_of_cusp_sums {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℂ_[p] → ℂ_[p]) (hf : ∀ d, f d 1 = 0)
    (h : ∀ z : Fin n → ℂ_[p], (∀ d, isPPowerRootOfUnity p (z d)) → ∏ d, z d = 1 → (∃ d, z d ≠ 1) → ∃ S : ℤ,
      ∑ d, f d (z d) = ((S - (n - 1) : ℤ) : ℂ_[p]) ∧ ∀ s : Finset (Fin n), (∀ d, d ∉ s → z d = 1) →
        (n : ℤ) - s.card ≤ S ∧ S ≤ n - 2) (a : Fin n) : weightFunctionRelations (f a) := by
  have h2 : ∀ u, isPPowerRootOfUnity p u → u ≠ 1 → ∀ a b : Fin n, a ≠ b → f a u + f b u⁻¹ = -1 := fun u hu h1 a b hab => by
    obtain ⟨c, hac, hbc⟩ := exists_ne_ne_of_three_le₂ hn a b
    obtain ⟨S, hS, hb⟩ := h _ (T_z_of_three_points a b c hu (isPPowerRootOfUnity_inv hu) isPPowerRootOfUnity_one)
      (by rw [prod_threePointTuple, mul_one, mul_inv_cancel₀ (ne_zero_of_isPPowerRootOfUnity hu)]) ⟨a, by simp [threePointTuple, hab, hac, h1]⟩
    have := hb {a, b} fun d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      simp [threePointTuple, hd.1, hd.2]
    rw [Finset.card_pair hab] at this
    rw [sum_apply_threePointTuple hab hac hbc _ _ _ f hf, hf, add_zero, show S - (n - 1) = -1 by omega] at hS
    simpa using hS
  obtain ⟨b, hab, -⟩ := exists_ne_ne_of_three_le₂ hn a a
  obtain ⟨c, hac, hbc⟩ := exists_ne_ne_of_three_le₂ hn a b
  have hs : ∀ u, isPPowerRootOfUnity p u → ∀ b, f a u = f b u := fun u hu b => by
    by_cases h1 : u = 1
    · rw [h1, hf, hf]
    · exact apply_eq_of_add_inv_const hn f u (-1) (h2 u hu h1) a b
  refine ⟨hf a, fun u hu h1 => by rw [hs _ (isPPowerRootOfUnity_inv hu) b]; exact h2 u hu h1 a b hab, fun u v hu hv huv => ?_⟩
  have huvT := isPPowerRootOfUnity_mul hu hv
  obtain ⟨S, hS, hb⟩ := h _ (T_z_of_three_points a b c hu hv (isPPowerRootOfUnity_inv huvT))
    (by rw [prod_threePointTuple, mul_inv_cancel₀ (ne_zero_of_isPPowerRootOfUnity huvT)])
    ⟨c, by simpa [threePointTuple, hac.symm, hbc.symm, -mul_inv_rev] using huv⟩
  have h3 := hb {a, b, c} fun d hd => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    simp [threePointTuple, hd.1, hd.2.1, hd.2.2]
  have h4 : ({a, b, c} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
  rw [sum_apply_threePointTuple hab hac hbc _ _ _ f hf, ← hs v hv b] at hS
  refine ⟨n - 2 - S, by omega, by omega, ?_⟩
  have e2 := h2 _ huvT huv a c hac
  push_cast at hS ⊢
  linear_combination e2 - hS

end
end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
