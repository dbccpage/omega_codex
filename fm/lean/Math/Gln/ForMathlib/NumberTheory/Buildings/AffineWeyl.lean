import Gln.ForMathlib.NumberTheory.Buildings.Affine.Defs

namespace Science.Buildings.AffineWeyl

variable {n : ℕ} {i j : ZMod (n + 1)} {k : ℤ} {W : Type*} [Group W]

variable (hn : 0 < n) (cs : CoxeterSystem (affineA n) W)

@[simp] theorem act_simple (i : ZMod (n + 1)) (k : ℤ) : act hn cs (cs.simple i) k = refl i k := by
  rw [act, CoxeterSystem.lift_apply_simple]
  rfl

private theorem act_mul_simple (w : W) (i : ZMod (n + 1)) (k : ℤ) :
    act hn cs (w * cs.simple i) k = act hn cs w (refl i k) := by simp

theorem act_add_period (w : W) (k : ℤ) : act hn cs w (k + (n + 1)) = act hn cs w k + (n + 1) := by
  induction w using cs.simple_induction_right generalizing k with
  | one => simp
  | mul_simple_right w i ih => rw [act_mul_simple, act_mul_simple, refl_add_period, ih]

theorem act_lt_of_not_isRightDescent (w : W) : ∀ {i}, ¬cs.IsRightDescent w i →
    ∀ {k : ℤ}, (k : ZMod (n + 1)) = i → act hn cs w k < act hn cs w (k + 1) := by
  induction h : cs.length w using Nat.strong_induction_on generalizing w with | _ l ih
  subst h
  intro i hi k hk
  have h1 := one_ne hn
  rcases eq_or_ne w 1 with rfl | hw
  · simp
  obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  obtain ⟨w₁, rfl⟩ : ∃ w₁, w = w₁ * cs.simple j := ⟨w * cs.simple j, by simp⟩
  have hj₁ : ¬cs.IsRightDescent w₁ j := by
    rw [cs.isRightDescent_iff_not_isRightDescent_mul] at hj
    simpa using hj
  have hl₁ := cs.not_isRightDescent_iff.1 hj₁
  have asc₁ := @ih _ (by omega) w₁ rfl
  rw [act_mul_simple, act_mul_simple]
  by_cases hn' : n = 1
  · subst hn'
    have h₁ : i = j + 1 := (by decide : ∀ i j : ZMod (1 + 1), i ≠ j → i = j + 1) i j hij
    have h₂ : j = i + 1 := (by decide : ∀ i j : ZMod (1 + 1), i ≠ j → j = i + 1) i j hij
    have := asc₁ hj₁ (k := k - 1) (by push_cast; grind)
    have h₃ := act_add_period hn cs w₁ k
    rw [refl_of_succ hn (hk.trans h₁), refl_of_eq (k := k + 1) (by push_cast; grind)]
    rw [sub_add_cancel] at this
    rw [add_assoc]
    rw [Nat.cast_one] at h₃
    omega
  have h2 := two_ne hn hn'
  by_cases hi₁ : cs.IsRightDescent w₁ i
  swap
  · have h₁ : act hn cs w₁ (refl j k) ≤ act hn cs w₁ k := by
      by_cases h : (k : ZMod (n + 1)) = j + 1
      · simpa [refl_of_succ hn h] using (asc₁ hj₁ (k := k - 1) (by simp [h])).le
      · rw [refl_of_ne (hk ▸ hij) h]
    have h₂ : act hn cs w₁ (k + 1) ≤ act hn cs w₁ (refl j (k + 1)) := by
      by_cases h : ((k + 1 : ℤ) : ZMod (n + 1)) = j
      · exact refl_of_eq h ▸ (asc₁ hj₁ h).le
      · rw [refl_of_ne h (by push_cast; grind)]
    exact (h₁.trans_lt (asc₁ hi₁ hk)).trans_le h₂
  obtain ⟨w₂, rfl⟩ : ∃ w₂, w₁ = w₂ * cs.simple i := ⟨w₁ * cs.simple i, by simp⟩
  have hi₂ : ¬cs.IsRightDescent w₂ i := by
    rw [cs.isRightDescent_iff_not_isRightDescent_mul] at hi₁
    simpa using hi₁
  have hl₂ := cs.not_isRightDescent_iff.1 hi₂
  have hl := cs.not_isRightDescent_iff.1 hi
  have hM := cs.simple_mul_simple_pow i j
  by_cases hadj : j = i + 1 ∨ i = j + 1
  swap
  · rw [show affineA n i j = 2 by simp [affineA, hij, hn', hadj]] at hM
    have : w₂ * cs.simple i * cs.simple j * cs.simple i = w₂ * cs.simple j := by
      have := congrArg (w₂ * · * cs.simple j) hM
      simpa [pow_succ, ← mul_assoc] using this
    have := cs.length_mul_simple w₂ j
    grind
  rw [show affineA n i j = 3 by simp [affineA, hij, hn', hadj]] at hM
  by_cases hj₂ : cs.IsRightDescent w₂ j
  · obtain ⟨w₃, rfl⟩ : ∃ w₃, w₂ = w₃ * cs.simple j := ⟨w₂ * cs.simple j, by simp⟩
    have hl₃ := cs.isRightDescent_iff.1 hj₂
    have : w₃ * cs.simple j * cs.simple i * cs.simple j * cs.simple i =
        w₃ * cs.simple i * cs.simple j := by
      rw [← mul_left_inj (cs.simple j * cs.simple i)]
      have h' := congrArg (w₃ * ·⁻¹) hM
      simpa [pow_succ, ← mul_assoc] using h'
    rw [cs.simple_mul_simple_cancel_right] at hl₃
    have := cs.length_mul_simple w₃ i
    have := cs.length_mul_simple (w₃ * cs.simple i) j
    grind
  have asc₂ := @ih _ (by omega) w₂ rfl _ hj₂
  rw [act_mul_simple, act_mul_simple]
  rcases hadj with rfl | rfl
  · rw [refl_of_ne (k := k) (by grind) (by grind), refl_of_eq hk,
      refl_of_eq (k := k + 1) (by simp [hk]),
      refl_of_ne (k := k + 1 + 1) (by push_cast; grind) (by push_cast; grind)]
    exact asc₂ (by simp [hk])
  · rw [refl_of_succ hn hk, refl_of_ne (k := k - 1) (by push_cast; grind) (by push_cast; grind),
      refl_of_ne (i := j) (k := k + 1) (by push_cast; grind) (by push_cast; grind),
      refl_add_one hn hk]
    simpa using asc₂ (k := k - 1) (by simp [hk])

private theorem act_lt_of_isRightDescent {w : W} (hi : cs.IsRightDescent w i)
    (hk : (k : ZMod (n + 1)) = i) : act hn cs w (k + 1) < act hn cs w k := by
  have := act_lt_of_not_isRightDescent hn cs _
    (cs.isRightDescent_iff_not_isRightDescent_mul.1 hi) hk
  rwa [act_mul_simple, act_mul_simple, refl_of_eq hk, refl_add_one hn hk] at this

omit hn cs

private theorem val_add (k : ℤ) : (k : ZMod (n + 1)).val + (n + 1 : ℤ) * (k / (n + 1)) = k := by
  rw [ZMod.val_intCast]
  exact Int.emod_add_mul_ediv k (n + 1)

theorem eq_val_add {F : ℤ → ℤ} {m : ℤ} (hF : ∀ k, F (k + (n + 1)) = F k + m) (k : ℤ) :
    F k = F (k : ZMod (n + 1)).val + m * (k / (n + 1)) := by
  conv_lhs => rw [← val_add (n := n) k]
  simpa only [mul_comm, smul_eq_mul, AddConstMap.coe_mk] using
    AddConstMapClass.map_add_zsmul (AddConstMap.mk F hF) ((k : ZMod (n + 1)).val : ℤ) (k / (n + 1))

theorem base_add_period (i : ZMod (n + 1)) (k : ℤ) : base i (k + (n + 1)) = base i k + 1 := by
  rw [base, base, ← Int.add_mul_ediv_right _ 1 (by omega : (n + 1 : ℤ) ≠ 0)]
  congr 1
  ring

theorem monotone_base (i : ZMod (n + 1)) : Monotone (base i) :=
  fun _ _ h => Int.ediv_le_ediv (by omega) (by omega)

private theorem add_one_ediv {N : ℤ} (hN : 0 < N) (a : ℤ) :
    (a + 1) / N = a / N + if N ∣ a + 1 then 1 else 0 := by
  have h₁ := Int.emod_add_mul_ediv a N
  have h₂ := Int.emod_nonneg a hN.ne'
  have h₃ := Int.emod_lt_of_pos a hN
  by_cases h : a % N + 1 = N
  · have : a + 1 = N * (a / N + 1) := by linear_combination h - h₁
    rw [if_pos ⟨_, this⟩, this, Int.mul_ediv_cancel_left _ hN.ne']
  · have := (Int.ediv_emod_unique (a := a + 1) (r := a % N + 1) (q := a / N) hN).2
      ⟨by omega, by omega, by omega⟩
    rw [if_neg (by rw [Int.dvd_iff_emod_eq_zero]; omega), this.1, add_zero]

theorem base_add_one (i : ZMod (n + 1)) (k : ℤ) :
    base i (k + 1) = base i k + if (k : ZMod (n + 1)) = i then 1 else 0 := by
  have h : (k : ZMod (n + 1)) = i ↔ (n + 1 : ℤ) ∣ k - i.val - 1 + 1 := by
    rw [sub_add_cancel, ← sub_eq_zero, ← Nat.cast_add_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rw [base, base, show k + 1 - i.val - 1 = k - i.val - 1 + 1 by ring,
    add_one_ediv (by omega)]
  simp only [h]

private theorem base_refl (hn : 0 < n) (h : j ≠ i) (k : ℤ) : base i (refl j k) = base i k := by
  by_cases h₀ : (k : ZMod (n + 1)) = j
  · rw [refl_of_eq h₀, base_add_one, if_neg (h₀ ▸ h), add_zero]
  by_cases h₁ : (k : ZMod (n + 1)) = j + 1
  · have := base_add_one i (k - 1)
    rw [if_neg (by simpa [h₁] using h), sub_add_cancel, add_zero] at this
    rw [refl_of_succ hn h₁, this]
  · rw [refl_of_ne h₀ h₁]

theorem exists_eq_base {F : ℤ → ℤ} (hF : ∀ k, F (k + (n + 1)) = F k + 1) (hm : Monotone F) :
    ∃ (i : ZMod (n + 1)) (c : ℤ), ∀ k, F k = base i k + c := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, F k₀ < F (k₀ + 1) := by
    by_contra! h
    have := antitone_int_of_succ_le h (show (0 : ℤ) ≤ 0 + (n + 1) by omega)
    rw [hF] at this
    omega
  refine ⟨k₀, F k₀ + 1 - k₀ / (n + 1), fun k => ?_⟩
  have hN : (0 : ℤ) < n + 1 := by omega
  have h₁ := Int.emod_add_mul_ediv (k - k₀ - 1) (n + 1)
  have h₂ := Int.emod_nonneg (k - k₀ - 1) hN.ne'
  have h₃ := Int.emod_lt_of_pos (k - k₀ - 1) hN
  have h₄ := AddConstMapClass.map_add_zsmul (AddConstMap.mk F hF) (k₀ + 1 + (k - k₀ - 1) % (n + 1))
    ((k - k₀ - 1) / (n + 1))
  have h₅ := hm (show k₀ + 1 ≤ k₀ + 1 + (k - k₀ - 1) % (n + 1) by omega)
  have h₆ := hm (show k₀ + 1 + (k - k₀ - 1) % (n + 1) ≤ k₀ + (n + 1) by omega)
  have h₇ : base (k₀ : ZMod (n + 1)) k = (k - k₀ - 1) / (n + 1) + k₀ / (n + 1) := by
    rw [base, ← Int.add_mul_ediv_left _ _ hN.ne']
    congr 1
    linear_combination -val_add (n := n) k₀
  rw [AddConstMap.coe_mk, smul_eq_mul, smul_eq_mul, mul_comm _ (n + 1 : ℤ),
    show k₀ + 1 + (k - k₀ - 1) % (n + 1) + (n + 1) * ((k - k₀ - 1) / (n + 1)) = k by omega] at h₄
  rw [hF] at h₆
  omega

variable (hn : 0 < n) (cs : CoxeterSystem (affineA n) W)

theorem base_act_of_mem {w : W} (hw : w ∈ maxParabolic cs i) (k : ℤ) :
    base i (act hn cs w k) = base i k := by
  induction hw using Subgroup.closure_induction generalizing k with
  | mem w hw =>
    obtain ⟨j, hj, rfl⟩ := hw
    rw [act_simple, base_refl hn hj]
  | one => simp
  | mul w w' _ _ h h' => rw [map_mul, Equiv.Perm.mul_apply, h, h']
  | inv w _ h => simpa using (h (act hn cs w⁻¹ k)).symm

theorem mem_of_base_act_eq (w : W) {c : ℤ} (h : ∀ k, base i (act hn cs w k) = base j k + c) :
    i = j ∧ w ∈ maxParabolic cs j := by
  induction hl : cs.length w using Nat.strong_induction_on generalizing w with | _ l ih
  subst hl
  have hj := base_add_one j j.val
  rw [if_pos (by simp)] at hj
  rcases eq_or_ne w 1 with rfl | hw
  · refine ⟨by_contra fun hij => ?_, one_mem _⟩
    have hi := base_add_one i j.val
    simp only [map_one, Equiv.Perm.one_apply] at h
    rw [if_neg (by simpa using Ne.symm hij), h, h] at hi
    omega
  obtain ⟨l, hl⟩ := cs.exists_rightDescent_of_ne_one hw
  have hlj : l ≠ j := by
    rintro rfl
    have := monotone_base i (act_lt_of_isRightDescent hn cs hl (k := l.val) (by simp)).le
    rw [h, h] at this
    omega
  obtain ⟨h₁, h₂⟩ := ih _ hl _ (fun k => by rw [act_mul_simple, h, base_refl hn hlj]) rfl
  exact ⟨h₁, (mul_mem_cancel_right (show cs.simple l ∈ maxParabolic cs j from
    Subgroup.subset_closure ⟨l, hlj, rfl⟩)).1 h₂⟩

private def potential (n : ℕ) (m : ℤ) (F : ℤ → ℤ) : ℕ :=
  (∑ x : ZMod (n + 1), ((n + 1) * F x.val - m * x.val) ^ 2).toNat

include hn in
private theorem potential_lt {m : ℤ} (hm : 0 < m) {F : ℤ → ℤ}
    (hF : ∀ k, F (k + (n + 1)) = F k + m) (hk : F (k + 1) < F k) :
    potential n m (fun l => F (refl (k : ZMod (n + 1)) l)) < potential n m F := by
  have hper {F : ℤ → ℤ} (hF : ∀ k, F (k + (n + 1)) = F k + m) (k : ℤ) :
      (n + 1) * F (k : ZMod (n + 1)).val - m * (k : ZMod (n + 1)).val = (n + 1) * F k - m * k := by
    rw [eq_val_add hF k]
    linear_combination -m * val_add (n := n) k
  have hF' (l) : F (refl (k : ZMod (n + 1)) (l + (n + 1))) = F (refl (k : ZMod (n + 1)) l) + m := by
    rw [refl_add_period, hF]
  have h₁ := hper (F := fun l => F (refl (k : ZMod (n + 1)) l)) hF' k
  have h₂ := hper (F := fun l => F (refl (k : ZMod (n + 1)) l)) hF' (k + 1)
  simp only [refl_of_eq (k := k) rfl, refl_add_one (k := k) hn rfl] at h₁ h₂
  suffices H : ∑ x : ZMod (n + 1), ((n + 1) * F (refl (k : ZMod (n + 1)) x.val) - m * x.val) ^ 2 <
      ∑ x : ZMod (n + 1), ((n + 1) * F x.val - m * x.val) ^ 2 from
    (Int.toNat_lt_toNat ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans_lt H)).2 H
  rw [← sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_subset
    (Finset.subset_univ {(k : ZMod (n + 1)), ((k + 1 : ℤ) : ZMod (n + 1))}),
    Finset.sum_pair (by push_cast; exact (one_ne hn _).symm), hper hF, hper hF, h₁, h₂]
  · have : 0 < (n + 1) * m * (F k - F (k + 1)) := by
      have : 0 < F k - F (k + 1) := by omega
      positivity
    linarith
  · intro x _ hx
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [refl_of_ne (by simpa using hx.1) (by simpa using hx.2), sub_self]

theorem exists_monotone {m : ℤ} (hm : 0 < m) {F : ℤ → ℤ} (hF : ∀ k, F (k + (n + 1)) = F k + m) :
    ∃ w : W, Monotone fun k => F (act hn cs w k) := by
  induction hl : potential n m F using Nat.strong_induction_on generalizing F with | _ l ih
  subst hl
  by_cases hmono : ∀ k, F k ≤ F (k + 1)
  · exact ⟨1, by simpa using monotone_int_of_le_succ hmono⟩
  obtain ⟨k, hk⟩ := not_forall.1 hmono
  obtain ⟨w, hw⟩ := @ih _ (potential_lt hn hm hF (not_le.1 hk)) _
    (fun l => by rw [refl_add_period, hF]) rfl
  exact ⟨cs.simple k * w, by simpa using hw⟩

theorem exists_chamber {T : Type*} [Finite T] [Nonempty T] {F : T → ℤ → ℤ}
    (hF : ∀ t k, F t (k + (n + 1)) = F t k + 1) (h : ∀ s t, Monovary (F s) (F t)) :
    ∃ w : W, ∀ t, ∃ (i : ZMod (n + 1)) (c : ℤ), ∀ k, F t k = base i (act hn cs w⁻¹ k) + c := by
  have := Fintype.ofFinite T
  obtain ⟨w, hw⟩ := exists_monotone hn cs (m := Fintype.card T) (by simpa using Fintype.card_pos)
    (F := fun k => ∑ t, F t k) fun k => by simp [hF, Finset.sum_add_distrib]
  refine ⟨w, fun t => ?_⟩
  obtain ⟨i, c, hc⟩ := exists_eq_base (n := n) (F := fun k => F t (act hn cs w k))
    (fun k => by rw [act_add_period, hF]) fun k l hkl => le_of_not_gt fun H => (hw hkl).not_gt
      (Finset.sum_lt_sum (fun s _ => h s t H) ⟨t, Finset.mem_univ t, H⟩)
  exact ⟨i, c, fun k => by simpa using hc (act hn cs w⁻¹ k)⟩

theorem cast_act_ne (w : W) (k : ℤ) :
    ((act hn cs w k : ℤ) : ZMod (n + 1)) ≠ (act hn cs w (k + 1) : ℤ) := fun h => by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  have h₁ := AddConstMapClass.map_add_zsmul (AddConstMap.mk _ (act_add_period hn cs w)) k t
  rw [AddConstMap.coe_mk, smul_eq_mul, mul_comm t] at h₁
  have h₂ := (act hn cs w).injective (show act hn cs w (k + 1) = act hn cs w (k + (n + 1) * t) by
    push_cast at ht
    omega)
  have := Int.eq_one_of_dvd_one (a := n + 1) (by omega) ⟨t, add_left_cancel h₂⟩
  omega

end Science.Buildings.AffineWeyl
