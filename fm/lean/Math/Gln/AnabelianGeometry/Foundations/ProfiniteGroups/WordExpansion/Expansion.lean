import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WordExpansion.WeightedSumContinuity
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.FreeGroupStatements

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

theorem D_wsum_eq_ite (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] {d : ℕ}
    (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l]) (hP : IsWordCoordinateSystem l x fi)
    {M : Type} [AddCommGroup M] [Module ℤ_[l] M] (k : ℕ) (c : List (Fin d) → M) (i : Fin d)
    (g : F) :
    D x i (fun g => sumOverWordsWeightLe k (fun w => fi w g • c w)) g =
      if wt i ≤ k then sumOverWordsWeightLe (k - wt i) (fun w' => fi w' g • c (i :: w')) else 0 := by
  simp only [D]
  rw [sumOverWordsWeightLe_sub]
  have : (fun w => fi w (x i * g) • c w - fi w g • c w) = (fun w => match w with
      | [] => 0
      | j :: w' => if j = i then fi w' g • c (i :: w') else 0) := by
    funext w
    rw [← sub_smul]
    have h := difference_wordFunction l x fi hP i w g
    simp only [D] at h
    rw [h]
    cases w with
    | nil => simp
    | cons j w' =>
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  rw [this, ← sumOverWordsWeightLe_cons k i (fun w' => fi w' g • c (i :: w'))]
  congr 1

theorem eq_wordSum_of_difference_eq_zero (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {d : ℕ} (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l])
    (hden : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F)) (hP : IsWordCoordinateSystem l x fi)
    {M : Type} [AddCommGroup M] [Module ℤ_[l] M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℤ_[l] M] [T2Space M] :
    ∀ (k : ℕ) (ph : F → M), Continuous ph → (∀ w, k < wordWeight₂ w → IteratedWordDifference x w ph = 0) →
    ∀ g, ph g = sumOverWordsWeightLe k (fun w => fi w g • ev x w ph) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ph hc hv
  have hDph : ∀ i g, D x i ph g =
      if wt i ≤ k then sumOverWordsWeightLe (k - wt i) (fun w' => fi w' g • ev x (i :: w') ph) else 0 := by
    intro i g
    split_ifs with hk
    · have hlt : k - wt i < k := by have := one_le_letterWeight i; omega
      have hcD : Continuous (D x i ph) :=
        (hc.comp (continuous_const.mul continuous_id)).sub hc
      have := ih (k - wt i) hlt (D x i ph) hcD (fun w hw => hv (i :: w) (by
        rw [wtw_cons₂]; omega)) g
      exact this
    · have := hv [i] (by simp [wordWeight₂]; omega)
      exact congrFun this g
  let S : F → M := fun g => sumOverWordsWeightLe k (fun w => fi w g • ev x w ph)
  have hSc : Continuous S := continuous_sumOverWordsWeightLe l fi hP.1 k _
  have hinv : ∀ i g, (fun g => ph g - S g) (x i * g) = (fun g => ph g - S g) g := by
    intro i g
    have h1 := hDph i g
    have h2 := D_wsum_eq_ite l x fi hP k (fun w => ev x w ph) i g
    rw [← h2] at h1
    simp only [D, S] at h1 ⊢
    rw [sub_eq_sub_iff_sub_eq_sub] at h1
    exact h1
  have hconst := eq_apply_one_of_generator_invariant x hden (fun g => ph g - S g) (hc.sub hSc) hinv
  have hS1 : S 1 = ph 1 := by
    simp only [S]
    have : (fun w => fi w 1 • ev x w ph) = (fun w => if w = [] then ev x [] ph else 0) := by
      funext w
      rw [hP.2.2.1 w]
      split_ifs with h
      · subst h; simp
      · simp
    rw [this, sumOverWordsWeightLe_ite_nil]
    rfl
  intro g
  have := hconst g
  simp only [hS1, sub_self] at this
  exact sub_eq_zero.mp this

theorem word_expansion_holds : AuxiliaryStatementTwentyNine := by
  intro l _ F _ _ _ _ _ _ d x fi hS hP M _ _ _ _ _ _ ph k hc hv g
  exact eq_wordSum_of_difference_eq_zero l x fi hS.2.1.1 hP k ph hc hv g

end HasNonzeroRiemannRochSpace
end G
end PadicSections
