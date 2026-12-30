import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.DifferenceAndNorm

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem co_fin_val {z : ℤ_[p]} (hz : z ≠ 0) : ∃ k : ℕ, ¬ (p : ℤ_[p]) ^ (k + 1) ∣ z := by
  by_contra h
  push_neg at h
  apply hz
  have hb : ∀ k : ℕ, ‖z‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := fun k => by
    obtain ⟨w, hw⟩ := h k
    rw [hw, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one w)
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1).comp (Filter.tendsto_add_atTop_nat 1)
  have : ‖z‖ ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall fun k => hb k)
  exact norm_le_zero_iff.1 this

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem co_prim {W N : Subgroup F} (hWn : ∀ t y, t * y * t⁻¹ ∈ W ↔ y ∈ W) {x : F} {l : F → ℤ_[p]}
    (hl : IsContinuousHomKilling p W N l) (hlN : ∀ y ∈ W, conjugationNorm p x l y = 0) {y1 : F} (hy1 : y1 ∈ W) (hne : l y1 ≠ 0) :
    ∃ l' : F → ℤ_[p], IsContinuousHomKilling p W N l' ∧ (∀ y ∈ W, conjugationNorm p x l' y = 0) ∧ ∃ y ∈ W, ¬ (p : ℤ_[p]) ∣ l' y := by
  classical
  have hex : ∃ k : ℕ, ∃ m : F → ℤ_[p], (IsContinuousHomKilling p W N m ∧ ∀ y ∈ W, conjugationNorm p x m y = 0) ∧
      ¬ (p : ℤ_[p]) ^ (k + 1) ∣ m y1 := by
    obtain ⟨k, hk⟩ := co_fin_val p hne
    exact ⟨k, l, ⟨hl, hlN⟩, hk⟩
  obtain ⟨m, hmQ, hmk⟩ := Nat.find_spec hex
  by_contra hcon
  push_neg at hcon
  have hall := hcon m hmQ.1 hmQ.2
  obtain ⟨m', hm'Q, hm'e⟩ := co_div p hmQ.1 hall
  have hm'N : ∀ y ∈ W, conjugationNorm p x m' y = 0 := fun y hy => by
    have h := hmQ.2 y hy
    simp only [conjugationNorm] at h ⊢
    rw [Finset.sum_congr rfl fun j _ => hm'e _ ((hWn _ _).2 hy), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (co_p_ne p)
  rcases hk : Nat.find hex with _ | k
  · rw [hk, zero_add, pow_one] at hmk
    exact hmk (hall y1 hy1)
  · rw [hk] at hmk
    have hk' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ m' y1 := fun hd => hmk (by
      rw [hm'e _ hy1, pow_succ']
      exact mul_dvd_mul_left _ hd)
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    exact this ⟨m', ⟨hm'Q, hm'N⟩, hk'⟩

end

section
variable {F : Type} [Group F]

theorem co_zpow_add {W : Subgroup F} {f : F → ZMod p} (hf : ∀ y ∈ W, ∀ z ∈ W, f (y * z) = f y + f z)
    {y : F} (hy : y ∈ W) (k : ℕ) : f (y ^ k) = k * f y := by
  have h0 : f 1 = 0 := by
    have := hf 1 W.one_mem 1 W.one_mem
    rw [mul_one] at this; linear_combination -this
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [pow_succ, hf _ (W.pow_mem hy k) _ hy, ih]; push_cast; ring

theorem co_inv_add {W : Subgroup F} {f : F → ZMod p} (hf : ∀ y ∈ W, ∀ z ∈ W, f (y * z) = f y + f z)
    {y : F} (hy : y ∈ W) : f y⁻¹ = - f y := by
  have h0 : f 1 = 0 := by
    have := hf 1 W.one_mem 1 W.one_mem
    rw [mul_one] at this; linear_combination -this
  have := hf _ hy _ (W.inv_mem hy)
  rw [mul_inv_cancel, h0] at this; linear_combination -this

theorem co_prop {W : Subgroup F} {f lam : F → ZMod p} (hf : ∀ y ∈ W, ∀ z ∈ W, f (y * z) = f y + f z)
    (hl : ∀ y ∈ W, ∀ z ∈ W, lam (y * z) = lam y + lam z) {y3 : F} (hy3 : y3 ∈ W) (hl3 : lam y3 ≠ 0)
    (hv : ∀ y ∈ W, lam y = 0 → f y = 0) : ∃ c : ZMod p, ∀ y ∈ W, f y = c * lam y := by
  refine ⟨f y3 * (lam y3)⁻¹, fun y hy => ?_⟩
  set k := (lam y * (lam y3)⁻¹).val
  have hk : ((k : ℕ) : ZMod p) = lam y * (lam y3)⁻¹ := ZMod.natCast_zmod_val _
  have hm : y3 ^ k ∈ W := W.pow_mem hy3 k
  have hz : y * (y3 ^ k)⁻¹ ∈ W := W.mul_mem hy (W.inv_mem hm)
  have hlz : lam (y * (y3 ^ k)⁻¹) = 0 := by
    rw [hl _ hy _ (W.inv_mem hm), co_inv_add p hl hm, co_zpow_add p hl hy3, hk, mul_assoc,
      inv_mul_cancel₀ hl3, mul_one, add_neg_cancel]
  have hfz := hv _ hz hlz
  rw [hf _ hy _ (W.inv_mem hm), co_inv_add p hf hm, co_zpow_add p hf hy3, hk] at hfz
  linear_combination hfz

end

end
end AbsoluteGrothendieck.UniformWeights.Core
