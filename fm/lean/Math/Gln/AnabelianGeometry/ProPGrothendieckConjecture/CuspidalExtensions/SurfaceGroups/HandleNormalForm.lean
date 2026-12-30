import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]

def spM (L L' : List (Q × Q)) : Prop := L'.length = L.length ∧
  (L'.map fun x => x.1 * x.2 * x.1⁻¹ * x.2⁻¹).prod = (L.map fun x => x.1 * x.2 * x.1⁻¹ * x.2⁻¹).prod ∧
  (∀ H : Subgroup Q, IsClosed (H : Set Q) → (∀ x ∈ L', x.1 ∈ H ∧ x.2 ∈ H) → ∀ x ∈ L, x.1 ∈ H ∧ x.2 ∈ H) ∧
  ∀ l m : Q →ₜ* Multiplicative ℤ_[p],
    (L'.map fun x => toAdd (l x.1) * toAdd (m x.2) - toAdd (l x.2) * toAdd (m x.1)).sum =
    (L.map fun x => toAdd (l x.1) * toAdd (m x.2) - toAdd (l x.2) * toAdd (m x.1)).sum
def spP (Q : Type) [Group Q] [TopologicalSpace Q] : Prop := ∀ (b : Q) (s : ℤ_[p]), ∃ x, x * b = b * x ∧
  (∀ H : Subgroup Q, IsClosed (H : Set Q) → b ∈ H → x ∈ H) ∧ ∀ l : Q →ₜ* Multiplicative ℤ_[p], toAdd (l x) = s * toAdd (l b)
variable {p}

theorem handleMove_refl (L : List (Q × Q)) : spM p L L := ⟨rfl, rfl, fun _ _ h => h, fun _ _ => rfl⟩
theorem handleMove_trans {L L' L'' : List (Q × Q)} (h : spM p L L') (k : spM p L' L'') : spM p L L'' :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, fun H c t => h.2.2.1 H c (k.2.2.1 H c t), fun l m => (k.2.2.2 l m).trans (h.2.2.2 l m)⟩
theorem handleMove_cons {L L' : List (Q × Q)} (x : Q × Q) (h : spM p L L') : spM p (x :: L) (x :: L') := by
  refine ⟨by simp [h.1], by simp only [List.map_cons, List.prod_cons, h.2.1], fun H c t => ?_, fun l m => by
    simp only [List.map_cons, List.sum_cons, h.2.2.2 l m]⟩
  simp only [List.forall_mem_cons] at t ⊢
  exact ⟨t.1, h.2.2.1 H c t.2⟩

theorem exists_handleMove_twist_fst (hP : spP p Q) (e : Q →ₜ* Multiplicative ℤ_[p]) (a b : Q) (L : List (Q × Q)) (r : ℤ_[p]) (h : toAdd (e b) ∣ r - toAdd (e a)) :
    ∃ a', spM p ((a, b) :: L) ((a', b) :: L) ∧ toAdd (e a') = r := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨x, h1, h2, h3⟩ := hP b s
  refine ⟨a * x, ⟨rfl, ?_, fun H c t => ?_, fun l m => ?_⟩, ?_⟩
  · simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc a x b, h1]; group
  · simp only [List.forall_mem_cons] at t ⊢
    refine ⟨⟨?_, t.1.2⟩, t.2⟩
    simpa using H.mul_mem t.1.1 (H.inv_mem (h2 H c t.1.2))
  · simp only [List.map_cons, List.sum_cons, map_mul, toAdd_mul, h3]; ring
  · simp only [map_mul, toAdd_mul, h3]; linear_combination -hs

theorem exists_handleMove_twist_snd (hP : spP p Q) (e : Q →ₜ* Multiplicative ℤ_[p]) (a b : Q) (L : List (Q × Q)) (r : ℤ_[p]) (h : toAdd (e a) ∣ r - toAdd (e b)) :
    ∃ b', spM p ((a, b) :: L) ((a, b') :: L) ∧ toAdd (e b') = r := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨x, h1, h2, h3⟩ := hP a s
  refine ⟨b * x, ⟨rfl, ?_, fun H c t => ?_, fun l m => ?_⟩, ?_⟩
  · simp only [List.map_cons, List.prod_cons]
    have : a * (b * x) * a⁻¹ * (b * x)⁻¹ = a * b * x * (x * a)⁻¹ * b⁻¹ := by group
    rw [this, h1]; group
  · simp only [List.forall_mem_cons] at t ⊢
    refine ⟨⟨t.1.1, ?_⟩, t.2⟩
    simpa using H.mul_mem t.1.2 (H.inv_mem (h2 H c t.1.1))
  · simp only [List.map_cons, List.sum_cons, map_mul, toAdd_mul, h3]; ring
  · simp only [map_mul, toAdd_mul, h3]; linear_combination -hs

theorem handleMove_swap (a b c d : Q) (L : List (Q × Q)) : spM p ((a, b) :: (c, d) :: L)
    ((a * b * a⁻¹ * b⁻¹ * c * (a * b * a⁻¹ * b⁻¹)⁻¹, a * b * a⁻¹ * b⁻¹ * d * (a * b * a⁻¹ * b⁻¹)⁻¹) :: (a, b) :: L) := by
  refine ⟨rfl, ?_, fun H _ t => ?_, fun l m => ?_⟩
  · simp only [List.map_cons, List.prod_cons]; group
  · simp only [List.forall_mem_cons] at t ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := t
    have hk : a * b * a⁻¹ * b⁻¹ ∈ H := H.mul_mem (H.mul_mem (H.mul_mem h3 h4) (H.inv_mem h3)) (H.inv_mem h4)
    rw [H.mul_mem_cancel_right (H.inv_mem hk), H.mul_mem_cancel_left hk] at h1 h2
    exact ⟨⟨h3, h4⟩, ⟨h1, h2⟩, h5⟩
  · simp only [List.map_cons, List.sum_cons, map_mul, map_inv, toAdd_mul, toAdd_inv]; ring

theorem handleMove_mix (a b c d : Q) (L : List (Q × Q)) : spM p ((a, b) :: (c, d) :: L)
    ((a * (b⁻¹ * c)⁻¹, b⁻¹ * c * b * (b⁻¹ * c)⁻¹) :: (b⁻¹ * c * c * (b⁻¹ * c)⁻¹, d * (b⁻¹ * c)⁻¹) :: L) := by
  refine ⟨rfl, ?_, fun H _ t => ?_, fun l m => ?_⟩
  · simp only [List.map_cons, List.prod_cons]; group
  · simp only [List.forall_mem_cons] at t ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := t
    have hk : b⁻¹ * c ∈ H := by
      convert H.mul_mem (H.inv_mem h2) h3 using 1; group
    rw [H.mul_mem_cancel_right (H.inv_mem hk)] at h1 h2 h3 h4
    rw [H.mul_mem_cancel_left hk] at h2 h3
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
  · simp only [List.map_cons, List.sum_cons, map_mul, map_inv, toAdd_mul, toAdd_inv]; ring

theorem exists_handleMove_normalForm_head (hP : spP p Q) (e : Q →ₜ* Multiplicative ℤ_[p]) (a b : Q) (L : List (Q × Q)) :
    ∃ a' b', spM p ((a, b) :: L) ((a', b') :: L) ∧ toAdd (e a') = 0 ∧ (IsUnit (toAdd (e b')) → toAdd (e b') = 1) := by
  obtain ⟨b, h, hb⟩ : ∃ b', spM p ((a, b) :: L) ((a, b') :: L) ∧ toAdd (e b') ∣ toAdd (e a) := by
    rcases ValuationRing.dvd_total (toAdd (e b)) (toAdd (e a)) with h | h
    · exact ⟨b, handleMove_refl _, h⟩
    · obtain ⟨b', h1, h2⟩ := exists_handleMove_twist_snd hP e a b L (toAdd (e a)) (dvd_sub dvd_rfl h)
      exact ⟨b', h1, h2 ▸ dvd_rfl⟩
  by_cases hu : IsUnit (toAdd (e b))
  · obtain ⟨a1, h1, k1⟩ := exists_handleMove_twist_fst hP e a b L 1 hu.dvd
    obtain ⟨b1, h2, k2⟩ := exists_handleMove_twist_snd hP e a1 b L 1 (by rw [k1]; exact one_dvd _)
    obtain ⟨a2, h3, k3⟩ := exists_handleMove_twist_fst hP e a1 b1 L 0 (by rw [k2]; exact one_dvd _)
    exact ⟨a2, b1, handleMove_trans h (handleMove_trans h1 (handleMove_trans h2 h3)), k3, fun _ => k2⟩
  · obtain ⟨a1, h1, k1⟩ := exists_handleMove_twist_fst hP e a b L 0 (by simpa using hb)
    exact ⟨a1, b, handleMove_trans h h1, k1, fun h => (hu h).elim⟩

theorem exists_handleMove_second_character_zero (hP : spP p Q) (e : Q →ₜ* Multiplicative ℤ_[p]) (a b c d : Q) (L : List (Q × Q)) (ha : toAdd (e a) = 0) (hc : toAdd (e c) = 0)
    (h : toAdd (e b) ∣ toAdd (e d)) : ∃ a' b' c' d', spM p ((a, b) :: (c, d) :: L) ((a', b') :: (c', d') :: L) ∧ toAdd (e c') = 0 ∧ toAdd (e d') = 0 := by
  obtain ⟨a1, h1, k1⟩ := exists_handleMove_twist_fst hP e a b ((c, d) :: L) (toAdd (e b)) (by simp [ha])
  obtain ⟨b1, h2, k2⟩ := exists_handleMove_twist_snd hP e a1 b ((c, d) :: L) (-toAdd (e d)) (by rw [k1]; exact dvd_sub (dvd_neg.2 h) dvd_rfl)
  refine ⟨_, _, _, _, handleMove_trans h1 (handleMove_trans h2 (handleMove_mix a1 b1 c d L)), ?_, ?_⟩ <;>
  · simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, k2, hc]; ring

theorem exists_handleMove_normalForm (hP : spP p Q) (e : Q →ₜ* Multiplicative ℤ_[p]) (L : List (Q × Q)) : ∀ x : Q × Q,
    ∃ a b L', spM p (x :: L) ((a, b) :: L') ∧ toAdd (e a) = 0 ∧ (IsUnit (toAdd (e b)) → toAdd (e b) = 1) ∧
      ∀ y ∈ L', toAdd (e y.1) = 0 ∧ toAdd (e y.2) = 0 := by
  induction L with
  | nil =>
    intro x
    obtain ⟨a, b, h, k⟩ := exists_handleMove_normalForm_head hP e x.1 x.2 []
    exact ⟨a, b, [], h, k.1, k.2, by simp⟩
  | cons y L ih =>
    intro x
    obtain ⟨c, d, L', h1, hc, -, hL⟩ := ih y
    obtain ⟨a, b, h2, ha, -⟩ := exists_handleMove_normalForm_head hP e x.1 x.2 ((c, d) :: L')
    obtain ⟨a1, b1, c1, d1, h3, k⟩ : ∃ a' b' c' d', spM p ((a, b) :: (c, d) :: L') ((a', b') :: (c', d') :: L') ∧ toAdd (e c') = 0 ∧ toAdd (e d') = 0 := by
      rcases ValuationRing.dvd_total (toAdd (e b)) (toAdd (e d)) with h | h
      · exact exists_handleMove_second_character_zero hP e a b c d L' ha hc h
      · obtain ⟨a', b', c', d', h4, k⟩ := exists_handleMove_second_character_zero hP e (a * b * a⁻¹ * b⁻¹ * c * (a * b * a⁻¹ * b⁻¹)⁻¹)
          (a * b * a⁻¹ * b⁻¹ * d * (a * b * a⁻¹ * b⁻¹)⁻¹) a b L' (by simp [hc]) ha (by simpa using h)
        exact ⟨a', b', c', d', handleMove_trans (handleMove_swap a b c d L') h4, k⟩
    obtain ⟨a2, b2, h4, k2⟩ := exists_handleMove_normalForm_head hP e a1 b1 ((c1, d1) :: L')
    exact ⟨a2, b2, _, handleMove_trans (handleMove_cons x h1) (handleMove_trans h2 (handleMove_trans h3 h4)), k2.1, k2.2, List.forall_mem_cons.2 ⟨k, hL⟩⟩
end ProPGrothendieck.CuspidalExtension
