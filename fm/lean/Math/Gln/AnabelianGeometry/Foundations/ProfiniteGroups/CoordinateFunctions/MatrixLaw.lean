import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CoordinateFunctions.MatrixRecursion

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

section
variable (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {d : ℕ} (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l])

theorem wordMatrix_eq_ite_prod_zip (hfi : IsWordCoordinateSystem l x fi) (de : F ≃ₜ* F)
    (h2a : ∀ v i, 1 ≤ wordWeight₂ v ∧ wordWeight₂ v < wt i → fi v (de (x i)) = 0)
    (h2b : ∀ v i, wordWeight₂ v = 2 ∧ wt i = 2 ∧ v ≠ [i] → fi v (de (x i)) = 0) :
    ∀ w' w, wordWeight₂ w = wordWeight₂ w' → R l x fi de w w' =
      if w.length = w'.length then
        ((w.zip w').map (fun p => if wt p.1 = wt p.2 then fi [p.1] (de (x p.2)) else 0)).prod
      else 0 := by
  have h3 := iteratedWordDifference_eq_zero_of_wtw_lt l x fi hfi de h2a
  have hR0 : ∀ u w'', wordWeight₂ u < wordWeight₂ w'' → R l x fi de u w'' = 0 := by
    intro u w'' h; simp only [R, ev]; rw [h3 w'' u h]; rfl
  intro w'
  induction w' with
  | nil =>
    intro w h
    rw [wtw_nil] at h
    cases w with
    | nil => simp [R, ev, IteratedWordDifference, hfi.2.1]
    | cons a w => rw [wtw_cons] at h; have := one_le_wt₂ a; omega
  | cons i w'' ih =>
    intro w h
    rw [wordMatrix_cons_eq_sum_take_drop l x fi hfi de w i w'']
    cases w with
    | nil => rw [wtw_nil, wtw_cons] at h; have := one_le_wt₂ i; omega
    | cons a w1 =>
      have hsum : ∑ t ∈ Finset.Ico 1 ((a :: w1).length + 1),
          fi ((a :: w1).take t) (de (x i)) * R l x fi de ((a :: w1).drop t) w'' =
          fi [a] (de (x i)) * R l x fi de w1 w'' := by
        rw [Finset.sum_eq_single 1]
        · rfl
        · intro t ht ht1
          rw [Finset.mem_Ico] at ht
          have hlen : ((a :: w1).take t).length = t := len_take _ t (by omega)
          have hlw := length_le_wtw ((a :: w1).take t)
          have hs := wtw_eq_take_add_drop (a :: w1) t
          have hi := wt_le_two i
          rw [wtw_cons i w''] at h
          rcases lt_trichotomy (wordWeight₂ ((a :: w1).take t)) (wt i) with hl | he | hg
          · rw [h2a _ _ ⟨by omega, hl⟩, zero_mul]
          · have hne : (a :: w1).take t ≠ [i] := fun e => by
              rw [e] at hlen; simp at hlen; omega
            rw [h2b _ _ ⟨by omega, by omega, hne⟩, zero_mul]
          · rw [hR0 _ _ (by omega), mul_zero]
        · intro h1; exfalso; apply h1; simp
      rw [hsum]
      have hw1 := wtw_cons a w1
      have hw2 := wtw_cons i w''
      have ha1 := one_le_wt₂ a
      rcases lt_trichotomy (wt a) (wt i) with hl | he | hg
      · rw [h2a [a] i ⟨by rw [wtw_cons, wtw_nil]; omega,
          by rw [wtw_cons, wtw_nil]; omega⟩, zero_mul]
        simp [List.zip_cons_cons, hl.ne]
      · rw [ih w1 (by omega)]
        by_cases hl : w1.length = w''.length
        · simp [List.zip_cons_cons, he, hl]
        · simp [List.zip_cons_cons, he, hl]
      · rw [hR0 w1 w'' (by omega), mul_zero]
        simp [List.zip_cons_cons, hg.ne']

end

theorem automorphism_matrix_law_of_expansion (hE : AuxiliaryStatementTwentyNine) : AutomorphismMatrixLaw := by
  intro l _ F _ _ _ _ _ _ d x fi hS hfi de hde
  have h2 : ∀ v i, _ := fun v i => wordCoordinate_image_eq_zero_of_wtw l x fi hfi de hde v i
  have h2a : ∀ v i, 1 ≤ wordWeight₂ v ∧ wordWeight₂ v < wt i → fi v (de (x i)) = 0 := fun v i => (h2 v i).1
  have h2b : ∀ v i, wordWeight₂ v = 2 ∧ wt i = 2 ∧ v ≠ [i] → fi v (de (x i)) = 0 :=
    fun v i => (h2 v i).2
  have h3 := iteratedWordDifference_eq_zero_of_wtw_lt l x fi hfi de h2a
  have h5 : ∀ w g, fi w (de g) = sumOverWordsWeightLe (wordWeight₂ w) (fun w' => R l x fi de w w' * fi w' g) := by
    intro w g
    rw [hE l F d x fi hS hfi ℤ_[l] (fun g => fi w (de g)) (wordWeight₂ w)
      ((hfi.1 w).comp (map_continuous de)) (fun w' hw' => h3 w' w hw') g]
    unfold sumOverWordsWeightLe
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · show fi _ g • ev x _ _ = R l x fi de w _ * fi _ g
      rw [smul_eq_mul, mul_comm]; rfl
    · rfl
  refine ⟨fun w i w' => wordMatrix_cons_eq_sum_take_drop l x fi hfi de w i w', h2, fun w w' h => h3 w' w h,
    fun w w' h => wordMatrix_eq_ite_prod_zip l x fi hfi de h2a h2b w' w h, h5, ?_⟩
  intro de' _ w w''
  have hf : (fun g => fi w ((de'.trans de) g)) =
      fun g => sumOverWordsWeightLe (wordWeight₂ w) (fun w' => R l x fi de w w' * fi w' (de' g)) := by
    funext g; exact h5 w (de' g)
  show ev x w'' (fun g => fi w ((de'.trans de) g)) = _
  rw [hf]
  simp only [ev]
  rw [Dw_wsum_mul x (wordWeight₂ w) (fun w' => R l x fi de w w') w'' (fun w' g => fi w' (de' g))]
  rfl

end HasNonzeroRiemannRochSpace
end G
end PadicSections
