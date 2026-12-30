import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.HomogeneousComponents

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {w : Fin (m + 1) → ℤ}

structure isGradedKernelBasis (w : Fin (m + 1) → ℤ) {ι J : Type} [Fintype ι] [Fintype J] (wa : ι → ℤ) (lam : ι → PS m CC)
    (wj : J → ℤ) (B : J → ι → PS m CC) : Prop where
  hm : ∀ j a, isWeightHomogeneous w (B j a) (wj j - wa a)
  ker : ∀ j, ∑ a, B j a * lam a = 0
  ind : ∀ t : J → PS m CC, (∀ a, ∑ j, t j * B j a = 0) → ∀ j, t j = 0
  gen : ∀ x : ι → PS m CC, ∑ a, x a * lam a = 0 → ∃ t : J → PS m CC, ∀ a, x a = ∑ j, t j * B j a

theorem isWeightHomogeneous_sub {f g : PS m CC} {k : ℤ} (h : isWeightHomogeneous w f k) (h2 : isWeightHomogeneous w g k) : isWeightHomogeneous w (f - g) k := by
  unfold isWeightHomogeneous at *
  rw [seriesEuler_sub, h, h2]; ring

theorem isWeightHomogeneous_ite {ι : Type} [DecidableEq ι] (wa : ι → ℤ) {f : PS m CC} {k : ℤ} (a b : ι)
    (h : isWeightHomogeneous w f (k - wa b)) : isWeightHomogeneous w (if a = b then f else 0) (k - wa a) := by
  split_ifs with e
  · rw [e]; exact h
  · exact isWeightHomogeneous_zero _

theorem isGradedKernelBasis.coord {ι J : Type} [Fintype ι] [Fintype J] {wa : ι → ℤ} {lam : ι → PS m CC} {wj : J → ℤ}
    {B : J → ι → PS m CC} (H : isGradedKernelBasis w wa lam wj B) {x : ι → PS m CC} {t : J → PS m CC} {k : ℤ}
    (hx : ∀ a, isWeightHomogeneous w (x a) (k - wa a)) (ht : ∀ a, x a = ∑ j, t j * B j a) (j : J) :
    isWeightHomogeneous w (t j) (k - wj j) := by
  have := H.ind (fun j => WeightedEulerOperator w (t j) - ((k - wj j : ℤ) : PS m CC) * t j) (fun a => by
    have h1 := hx a
    rw [isWeightHomogeneous, ht a, seriesEuler_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [seriesEuler_mul, H.hm i a]
    push_cast
    ring) j
  exact sub_eq_zero.mp this

theorem k2_sum_sub {ι A : Type} [Fintype ι] [AddCommMonoid A] (q : ι → Prop) [DecidablePred q] (F : ι → A)
    (h : ∀ a, ¬ q a → F a = 0) : ∑ j : {a // q a}, F j = ∑ a, F a := by
  rw [← Fintype.sum_subtype_add_sum_subtype q F, Finset.sum_eq_zero (fun (j : {a // ¬ q a}) _ => h j.1 j.2), add_zero]

theorem exists_gradedKernelBasis_of_dvd [CharZero CC] {ι : Type} [Fintype ι] [DecidableEq ι] (wa : ι → ℤ) (lam : ι → PS m CC) (k : ℤ)
    (a0 : ι) (hl : ∀ a, isWeightHomogeneous w (lam a) (wa a + k)) (h0 : lam a0 ≠ 0) (hd : ∀ a, lam a0 ∣ lam a) :
    ∃ B : {a // a ≠ a0} → ι → PS m CC, isGradedKernelBasis w wa lam (fun j : {a // a ≠ a0} => wa j.1) B ∧
      ∀ (t : {a // a ≠ a0} → PS m CC) (j : {a // a ≠ a0}), ∑ i, t i * B i j = t j := by
  have hx : ∀ a, ∃ x, isWeightHomogeneous w x (wa a - wa a0) ∧ lam a = x * lam a0 := fun a => by
    obtain ⟨c, hc⟩ := hd a
    obtain ⟨x, y, h1, -, h2⟩ := k2_div2 (a := c) (b := 0) (hl a) (hl a0) (isWeightHomogeneous_zero 0) (by rw [hc]; ring)
    exact ⟨x, isWeightHomogeneous_of_eq h1 (by ring), by rw [h2]; ring⟩
  choose x hx1 hx2 using hx
  have hxa : x a0 = 1 := mul_right_cancel₀ h0 (by rw [← hx2, one_mul])
  let Bf : ι → ι → PS m CC := fun j a => (if a = j then 1 else 0) - if a = a0 then x j else 0
  have hc : ∀ (t : {a // a ≠ a0} → PS m CC) (j : {a // a ≠ a0}), ∑ i, t i * Bf i j = t j := fun t j => by
    simp [Bf, j.2, Subtype.val_inj]
  refine ⟨fun j => Bf j.1, ⟨fun j a => ?_, fun j => ?_, fun t ht j => ?_, fun y hy => ⟨fun j => y j, fun a => ?_⟩⟩, hc⟩
  · exact isWeightHomogeneous_sub (isWeightHomogeneous_ite wa a j (isWeightHomogeneous_of_eq isWeightHomogeneous_one (by ring))) (isWeightHomogeneous_ite wa a a0 (hx1 j))
  · simp only [Bf, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [one_mul, ← hx2, sub_self]
  · rw [← hc t j]; exact ht j
  · rw [k2_sum_sub (fun a => a ≠ a0) (fun j => y j * Bf j a) (fun b hb => by
      rw [not_not] at hb; subst hb; simp [Bf, hxa])]
    have h2 : ∑ j, y j * x j = 0 := mul_right_cancel₀ h0 (by
      rw [zero_mul, ← hy, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hx2 j]; ring)
    by_cases e : a = a0 <;> simp [Bf, e, mul_sub, Finset.sum_sub_distrib, h2]

theorem exists_gradedKernelBasis_of_regular_pair [CharZero CC] {ι : Type} [Fintype ι] [DecidableEq ι] (wa : ι → ℤ) (lam : ι → PS m CC) (k : ℤ)
    (a0 a1 : ι) (h01 : a0 ≠ a1) (hl : ∀ a, isWeightHomogeneous w (lam a) (wa a + k)) (h1 : lam a1 ≠ 0)
    (hd : ∀ a, ∃ x y, lam a = x * lam a0 + y * lam a1)
    (hs : ∀ x y, x * lam a0 + y * lam a1 = 0 → ∃ t, x = t * lam a1 ∧ y = -(t * lam a0)) :
    ∃ B : Option {a // a ≠ a0 ∧ a ≠ a1} → ι → PS m CC,
      isGradedKernelBasis w wa lam (fun j => j.elim (wa a0 + wa a1 + k) fun i => wa i) B ∧
      ∀ (t : Option {a // a ≠ a0 ∧ a ≠ a1} → PS m CC) (j : {a // a ≠ a0 ∧ a ≠ a1}),
        ∑ i, t i * B i j = t (some j) := by
  have hx : ∀ a, ∃ x y, isWeightHomogeneous w x (wa a - wa a0) ∧ isWeightHomogeneous w y (wa a - wa a1) ∧
      lam a = x * lam a0 + y * lam a1 ∧ (a = a0 → x = 1 ∧ y = 0) ∧ (a = a1 → x = 0 ∧ y = 1) := fun a => by
    by_cases e0 : a = a0
    · exact ⟨1, 0, isWeightHomogeneous_of_eq isWeightHomogeneous_one (by rw [e0]; ring), isWeightHomogeneous_zero _, by rw [e0]; ring,
        fun _ => ⟨rfl, rfl⟩, fun e => absurd (e0.symm.trans e) h01⟩
    by_cases e1 : a = a1
    · exact ⟨0, 1, isWeightHomogeneous_zero _, isWeightHomogeneous_of_eq isWeightHomogeneous_one (by rw [e1]; ring), by rw [e1]; ring,
        fun e => absurd e e0, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨c, d, hc⟩ := hd a
    obtain ⟨x, y, h1, h2, h3⟩ := k2_div2 (hl a) (hl a0) (hl a1) hc
    exact ⟨x, y, isWeightHomogeneous_of_eq h1 (by ring), isWeightHomogeneous_of_eq h2 (by ring), h3, fun e => absurd e e0,
      fun e => absurd e e1⟩
  choose x y hx hy hxy e0 e1 using hx
  let Bf : ι → ι → PS m CC := fun j a =>
    (if a = j then 1 else 0) - (if a = a0 then x j else 0) - if a = a1 then y j else 0
  let κ : ι → PS m CC := fun a => (if a = a0 then lam a1 else 0) - if a = a1 then lam a0 else 0
  let B : Option {a // a ≠ a0 ∧ a ≠ a1} → ι → PS m CC := fun j => j.elim κ fun i => Bf i
  have hc : ∀ (t : Option {a // a ≠ a0 ∧ a ≠ a1} → PS m CC) (j : {a // a ≠ a0 ∧ a ≠ a1}),
      ∑ i, t i * B i j = t (some j) := fun t j => by
    simp [B, Bf, κ, Fintype.sum_option, j.2.1, j.2.2, Subtype.val_inj]
  refine ⟨B, ⟨fun j a => ?_, fun j => ?_, fun t ht => ?_, fun z hz => ?_⟩, hc⟩
  · cases j with
    | none =>
      exact isWeightHomogeneous_sub (isWeightHomogeneous_ite wa a a0 (isWeightHomogeneous_of_eq (hl a1) (by show _ = wa a0 + wa a1 + k - _; ring)))
        (isWeightHomogeneous_ite wa a a1 (isWeightHomogeneous_of_eq (hl a0) (by show _ = wa a0 + wa a1 + k - _; ring)))
    | some j =>
      exact isWeightHomogeneous_sub (isWeightHomogeneous_sub (isWeightHomogeneous_ite wa a j (isWeightHomogeneous_of_eq isWeightHomogeneous_one (by simp)))
        (isWeightHomogeneous_ite wa a a0 (hx j))) (isWeightHomogeneous_ite wa a a1 (hy j))
  · cases j with
    | none => simp [B, κ, mul_sub, Finset.sum_sub_distrib, mul_comm]
    | some j =>
      simp only [B, Option.elim, Bf, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [one_mul, hxy j]; ring
  · have hs0 : ∀ j, t (some j) = 0 := fun j => by rw [← hc t j]; exact ht j
    have h2 := ht a0
    simp [Fintype.sum_option, hs0, B, κ, h01, h1] at h2
    intro j
    cases j with
    | none => exact h2
    | some j => exact hs0 j
  · obtain ⟨t, ht0, ht1⟩ := hs (∑ j, z j * x j) (∑ j, z j * y j) (by
      rw [← hz, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hxy j]; ring)
    refine ⟨fun j => j.elim t fun i => z i, fun a => ?_⟩
    rw [Fintype.sum_option]
    simp only [B, Option.elim]
    rw [k2_sum_sub (fun a => a ≠ a0 ∧ a ≠ a1) (fun j => z j * Bf j a) (fun b hb => by
      rw [not_and_or, not_not, not_not] at hb
      rcases hb with hb | hb
      · simp [Bf, e0 a0 rfl, hb]
      · simp [Bf, e1 a1 rfl, hb])]
    simp only [Bf, κ, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ht0, ht1]
    split_ifs <;> ring

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
