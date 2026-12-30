import Mathlib

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
section
variable {G K : Type} [Group G] [Field K] {V : Subgroup G} {w : G → K}

theorem additiveOn_one (h : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') : w 1 = 0 := by
  have h1 := h 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h1
  linear_combination -h1

theorem additiveOn_inv (h : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {v : G} (hv : v ∈ V) : w v⁻¹ = - w v := by
  have h1 := h _ (V.inv_mem hv) v hv
  rw [inv_mul_cancel, additiveOn_one h] at h1
  linear_combination -h1

theorem additiveOn_zpow (h : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {v : G} (hv : v ∈ V) (i : ℤ) :
    w (v ^ i) = i * w v := by
  induction i using Int.induction_on with
  | zero => simp [additiveOn_one h]
  | succ i ih => rw [zpow_add_one, h _ (V.zpow_mem hv _) v hv, ih]; push_cast; ring
  | pred i ih => rw [zpow_sub_one, h _ (V.zpow_mem hv _) _ (V.inv_mem hv), ih, additiveOn_inv h hv]; push_cast; ring

theorem additiveOn_pow (h : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {v : G} (hv : v ∈ V) (n : ℕ) :
    w (v ^ n) = n * w v := by
  have h1 := additiveOn_zpow h hv n
  rwa [zpow_natCast, Int.cast_natCast] at h1

def fxI (V : Subgroup G) (hN : V.Normal) (w : G → K) : Subgroup G where
  carrier := {a | ∀ v ∈ V, w (a⁻¹ * v * a) = w v}
  one_mem' := fun v _ => by simp
  mul_mem' := fun {a b} ha hb v hv => by
    rw [show (a * b)⁻¹ * v * (a * b) = b⁻¹ * (a⁻¹ * v * a) * b by group, hb _ (hN.conj_mem' v hv a), ha v hv]
  inv_mem' := fun {a} ha v hv => by
    rw [← ha _ (hN.conj_mem' v hv a⁻¹), show a⁻¹ * (a⁻¹⁻¹ * v * a⁻¹) * a = v by group]

theorem exists_mul_pow_eq_of_invariant (hN : V.Normal) (h : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {a v : G}
    (ha : a ∈ fxI V hN w) (hv : v ∈ V) (k : ℕ) : ∃ u ∈ V, (a * v) ^ k = a ^ k * u ∧ w u = k * w v := by
  induction k with
  | zero => exact ⟨1, V.one_mem, by simp, by simp [additiveOn_one h]⟩
  | succ k ih =>
    obtain ⟨u, hu, e, hw⟩ := ih
    refine ⟨a⁻¹ * u * a * v, V.mul_mem (hN.conj_mem' u hu a) hv, ?_, ?_⟩
    · rw [pow_succ, e, pow_succ]
      simp only [mul_assoc, mul_inv_cancel_left]
    · rw [h _ (hN.conj_mem' u hu a) v hv, ha u hu, hw]; push_cast; ring

theorem additiveOn_zpow_mul_pow_index (hN : V.Normal) (h : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {m v : G}
    (hm : m ∈ fxI V hN w) (hv : v ∈ V) (i : ℤ) :
    w ((m ^ i * v) ^ V.index) = i * w (m ^ V.index) + V.index * w v := by
  obtain ⟨u, hu, e, hw⟩ := exists_mul_pow_eq_of_invariant hN h ((fxI V hN w).zpow_mem hm i) hv V.index
  have e2 : (m ^ i) ^ V.index = (m ^ V.index) ^ i := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [e, e2, h _ (V.zpow_mem (V.pow_index_mem m) i) u hu, hw, additiveOn_zpow h (V.pow_index_mem m)]

theorem additiveOn_pow_index_mul (hN : V.Normal) (h : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {m : G}
    (hm : m ∈ fxI V hN w) {y y' : G} (hy : y ∈ Subgroup.zpowers m ⊔ V) (hy' : y' ∈ Subgroup.zpowers m ⊔ V) :
    w ((y * y') ^ V.index) = w (y ^ V.index) + w (y' ^ V.index) := by
  obtain ⟨a, ha, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
  obtain ⟨a', ha', v', hv', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy'
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha'
  have e : m ^ i * v * (m ^ j * v') = m ^ (i + j) * ((m ^ j)⁻¹ * v * m ^ j * v') := by
    rw [zpow_add]; simp only [mul_assoc, mul_inv_cancel_left]
  have hc := hN.conj_mem' v hv (m ^ j)
  rw [e, additiveOn_zpow_mul_pow_index hN h hm (V.mul_mem hc hv'), additiveOn_zpow_mul_pow_index hN h hm hv, additiveOn_zpow_mul_pow_index hN h hm hv', h _ hc v' hv',
    (fxI V hN w).zpow_mem hm j v hv]
  push_cast; ring

theorem le_of_independent_combinations {k : Type} [Field k] [Algebra k K] {a b : ℕ} (w : Fin a → G → K) (w' : Fin b → G → K)
    (c : Fin a → Fin b → k) (hc : ∀ j, ∀ v ∈ V, w j v = ∑ i, algebraMap k K (c j i) * w' i v)
    (hi : ∀ d : Fin a → k, (∀ v ∈ V, ∑ j, algebraMap k K (d j) * w j v = 0) → d = 0) : a ≤ b := by
  have hl : LinearIndependent k c := Fintype.linearIndependent_iff.mpr fun d hd j => by
    have h0 : ∀ i, ∑ j, d j * c j i = 0 := fun i => by simpa using congrFun hd i
    have h2 : d = 0 := hi d fun v hv => by
      have h1 : ∀ j, w j v = ∑ i, algebraMap k K (c j i) * w' i v := fun j => hc j v hv
      simp_rw [h1, Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, h0]
      simp
    rw [h2]; rfl
  simpa using hl.fintype_card_le_finrank

theorem le_of_index_le {V' : Subgroup G} (hle : V ≤ V') (h0 : V.index ≠ 0) (h : V.index ≤ V'.index) : V' ≤ V := by
  have key : ∀ r n n' : ℕ, r * n' = n → n ≠ 0 → n ≤ n' → r = 1 := by
    intro r n n' h1 h2 h3
    subst h1
    have hn : 0 < n' := Nat.pos_of_ne_zero fun h => h2 (by simp [h])
    have h4 := Nat.le_of_mul_le_mul_right (a := r) (b := 1) (by simpa using h3) hn
    have h5 : r ≠ 0 := fun h => h2 (by simp [h])
    omega
  exact Subgroup.relIndex_eq_one.mp (key _ _ _ (Subgroup.relIndex_mul_index hle) h0 h)

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
