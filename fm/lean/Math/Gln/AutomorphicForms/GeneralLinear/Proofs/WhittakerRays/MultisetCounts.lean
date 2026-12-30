import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open GeneralLinearForms.SatakeSystemBackground

namespace GeneralLinearForms.Proofs₂.IwahoriExponentProducts

theorem count_mul (A : Multiset ℂ) {r : ℂ} (hr : r ≠ 0) (z : ℂ) : (A.map (· * r)).count z = A.count (z / r) := by
  have h := Multiset.count_map_eq_count' (fun x : ℂ => x * r) A (mul_left_injective₀ hr) (z / r)
  simpa [div_mul_cancel₀ z hr] using h

theorem tensor_cons₂ (A : Multiset ℂ) (b : ℂ) (B : Multiset ℂ) : ten A (b ::ₘ B) = A.map (· * b) + ten A B := by
  simp only [ten, Multiset.map_cons, Multiset.bind_cons]

theorem card_tensor_eq_mul₃ (A B : Multiset ℂ) : (ten A B).card = A.card * B.card := by
  simp [ten, Multiset.card_bind, Function.comp_def]

theorem zero_notMem_ten_of_zero_notMem {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B) : (0 : ℂ) ∉ ten A B := by
  intro h
  simp only [ten, Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  rcases mul_eq_zero.1 hab with h0 | h0
  · exact hA (h0 ▸ ha)
  · exact hB (h0 ▸ hb)

theorem rhs (A : Multiset ℂ) (Q : ℂ) (o : ℂ → ℤ) (ho : ∀ z ≠ 0, o z = (A.count z : ℤ) - A.count (z / Q)) :
    ∀ β : List ℂ, (0 : ℂ) ∉ β → ∀ z ≠ 0, (β.map fun b => o (z / b)).sum = ((ten A β).count z : ℤ) - (ten A β).count (z / Q) := by
  intro β
  induction β with
  | nil => intro _ z _; simp [ten]
  | cons b β ih =>
    intro h0 z hz
    have hb : b ≠ 0 := fun h => h0 (by simp [h])
    have h0' : (0 : ℂ) ∉ β := fun h => h0 (by simp [h])
    have e : ((b :: β : List ℂ) : Multiset ℂ) = b ::ₘ (β : Multiset ℂ) := rfl
    rw [List.map_cons, List.sum_cons, ih h0' z hz, e, tensor_cons₂, Multiset.count_add, Multiset.count_add, count_mul A hb, count_mul A hb,
      ho _ (div_ne_zero hz hb), div_right_comm z b Q]
    push_cast; ring

theorem core (Q : ℂ) (hQ : 1 < ‖Q‖) (A B P : Multiset ℂ) (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B) (hP : (0 : ℂ) ∉ P)
    (h : ∀ z ≠ 0, (B.count z : ℤ) - B.count (z / Q) - P.count z = (A.count z : ℤ) - A.count (z / Q)) : P = 0 ∧ B = A := by
  have hQ0 : Q ≠ 0 := fun h0 => by simp [h0] at hQ; linarith
  have h' : ∀ z, (B.count z : ℤ) - B.count (z / Q) - P.count z = (A.count z : ℤ) - A.count (z / Q) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [Multiset.count_eq_zero_of_notMem hA, Multiset.count_eq_zero_of_notMem hB, Multiset.count_eq_zero_of_notMem hP]
    · exact h z hz
  have e : B + A.map (· * Q) = A + B.map (· * Q) + P := by
    ext z
    have := h' z
    simp only [Multiset.count_add, count_mul _ hQ0]
    omega
  have hP0 : P = 0 := by
    have := congrArg Multiset.card e
    simp only [Multiset.card_add, Multiset.card_map] at this
    exact Multiset.card_eq_zero.1 (by omega)
  refine ⟨hP0, ?_⟩
  subst hP0
  by_contra hne
  let T := (A + B).toFinset.filter fun z => B.count z ≠ A.count z
  have hT : T.Nonempty := by
    by_contra hT
    apply hne
    ext z
    by_contra hz
    apply hT
    refine ⟨z, Finset.mem_filter.2 ⟨?_, hz⟩⟩
    rw [Multiset.mem_toFinset, Multiset.mem_add]
    by_contra hm
    push Not at hm
    exact hz (by rw [Multiset.count_eq_zero_of_notMem hm.1, Multiset.count_eq_zero_of_notMem hm.2])
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image T (fun z => ‖z‖) hT
  have hz2 := (Finset.mem_filter.1 hz).2
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz2 (by rw [Multiset.count_eq_zero_of_notMem hA, Multiset.count_eq_zero_of_notMem hB])
  have hd : B.count (z / Q) ≠ A.count (z / Q) := by
    have := h' z
    simp only [Multiset.count_zero] at this
    omega
  have hm : z / Q ∈ T := by
    refine Finset.mem_filter.2 ⟨?_, hd⟩
    rw [Multiset.mem_toFinset, Multiset.mem_add]
    by_contra hm
    push Not at hm
    exact hd (by rw [Multiset.count_eq_zero_of_notMem hm.1, Multiset.count_eq_zero_of_notMem hm.2])
  have h1 := hmin _ hm
  rw [norm_div] at h1
  have h2 : ‖z‖ / ‖Q‖ < ‖z‖ := div_lt_self (norm_pos_iff.2 hz0) hQ
  linarith

end GeneralLinearForms.Proofs₂.IwahoriExponentProducts
