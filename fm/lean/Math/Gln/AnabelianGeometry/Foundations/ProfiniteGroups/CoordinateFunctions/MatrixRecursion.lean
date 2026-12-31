import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CoordinateFunctions.WeightTwoLetters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.AutomorphismMatrix
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.FreeGroupStatements

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

theorem val_lt_two_of_wt_eq_one {d : ℕ} {a : Fin d} (h : wt a = 1) : a.1 < 2 := by
  unfold wt at h; split_ifs at h with h' <;> omega

theorem two_le_val_of_wt_eq_two {d : ℕ} {a : Fin d} (h : wt a = 2) : 2 ≤ a.1 := by
  unfold wt at h; split_ifs at h with h' <;> omega

section
variable (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {d : ℕ} (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l])

theorem wordCoordinate_image_eq_zero_of_wtw (hfi : IsWordCoordinateSystem l x fi) (de : F ≃ₜ* F) (hde : KeepsWeightTwoLetterClasses x de)
    (v : List (Fin d)) (i : Fin d) :
    (1 ≤ wordWeight₂ v ∧ wordWeight₂ v < wt i → fi v (de (x i)) = 0) ∧
      (wordWeight₂ v = 2 ∧ wt i = 2 ∧ v ≠ [i] → fi v (de (x i)) = 0) := by
  have hi := wt_le_two i
  match v with
  | [] => simp [wtw_nil]
  | [a] =>
    have hw : wordWeight₂ [a] = wt a := by rw [wtw_cons, wtw_nil, add_zero]
    rw [hw]
    have ha1 := one_le_wt₂ a
    have ha2 := wt_le_two a
    refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
    · have hi2 : 2 ≤ i.1 := two_le_val_of_wt_eq_two (by omega)
      have ha : a.1 < 2 := val_lt_two_of_wt_eq_one (by omega)
      have hne : a ≠ i := fun e => by rw [e] at ha; omega
      exact (wordCoordinate_image_weight_two_letter_eq_zero l x fi hfi de hde i a a hi2 hne hne).1
    · have hne : a ≠ i := fun e => h3 (by rw [e])
      exact (wordCoordinate_image_weight_two_letter_eq_zero l x fi hfi de hde i a a (two_le_val_of_wt_eq_two h2) hne hne).1
  | [a, b] =>
    have hw : wordWeight₂ [a, b] = wt a + wt b := by
      rw [wtw_cons, wtw_cons, wtw_nil, add_zero]
    rw [hw]
    have ha1 := one_le_wt₂ a
    have hb1 := one_le_wt₂ b
    refine ⟨fun ⟨_, h⟩ => by omega, fun ⟨h1, h2, _⟩ => ?_⟩
    have ha : a.1 < 2 := val_lt_two_of_wt_eq_one (by omega)
    have hb : b.1 < 2 := val_lt_two_of_wt_eq_one (by omega)
    have hi2 := two_le_val_of_wt_eq_two h2
    have hna : a ≠ i := fun e => by rw [e] at ha; omega
    have hnb : b ≠ i := fun e => by rw [e] at hb; omega
    exact (wordCoordinate_image_weight_two_letter_eq_zero l x fi hfi de hde i a b hi2 hna hnb).2
  | a :: b :: c :: r =>
    have hw : wordWeight₂ (a :: b :: c :: r) = wt a + wt b + wt c + wordWeight₂ r := by
      rw [wtw_cons, wtw_cons, wtw_cons]; ring
    rw [hw]
    have := one_le_wt₂ a; have := one_le_wt₂ b; have := one_le_wt₂ c
    refine ⟨fun ⟨_, h⟩ => by omega, fun ⟨h1, _, _⟩ => by omega⟩

theorem len_take {d : ℕ} (w : List (Fin d)) (t : ℕ) (ht : t ≤ w.length) :
    (w.take t).length = t := by
  rw [List.length_take]; omega

theorem iteratedWordDifference_eq_zero_of_wtw_lt (hfi : IsWordCoordinateSystem l x fi) (de : F ≃ₜ* F)
    (h2a : ∀ v i, 1 ≤ wordWeight₂ v ∧ wordWeight₂ v < wt i → fi v (de (x i)) = 0) :
    ∀ w' w, wordWeight₂ w < wordWeight₂ w' → IteratedWordDifference x w' (fun g => fi w (de g)) = 0 := by
  intro w'
  induction w' with
  | nil => intro w h; rw [wtw_nil] at h; omega
  | cons i w' ih =>
    intro w h
    rw [wtw_cons] at h
    rw [Dw_fi_eq_sum_take_mul_Dw_drop l x fi hfi de i w w']
    funext g
    simp only [Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_Ico] at ht
    have hs := wtw_eq_take_add_drop w t
    by_cases hlt : wordWeight₂ (w.take t) < wt i
    · have hne : 1 ≤ wordWeight₂ (w.take t) := by
        have := length_le_wtw (w.take t)
        rw [len_take w t (by omega)] at this; omega
      rw [h2a _ _ ⟨hne, hlt⟩, zero_mul]
    · rw [ih (w.drop t) (by omega), Pi.zero_apply, mul_zero]

theorem wordMatrix_cons_eq_sum_take_drop (hfi : IsWordCoordinateSystem l x fi) (de : F ≃ₜ* F) (w : List (Fin d)) (i : Fin d)
    (w' : List (Fin d)) : R l x fi de w (i :: w') =
      ∑ t ∈ Finset.Ico 1 (w.length + 1), fi (w.take t) (de (x i)) * R l x fi de (w.drop t) w' := by
  simp only [R, ev]
  rw [Dw_fi_eq_sum_take_mul_Dw_drop l x fi hfi de i w w']

end

end HasNonzeroRiemannRochSpace
end G
end PadicSections
