import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PrescribedOrders

noncomputable section

namespace PadicSections
namespace G

open B Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ptTwBigG_gen [IsAlgClosed k] (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {l : ℕ}
    (hl : 1 ≤ l) (hlk : (l : k) ≠ 0) (S' : Finset (HPlace k F)) (w : HPlace k F → ZMod l)
    (hw : ∑ V ∈ S', w V = 0) (P : Finset (HPlace k F)) (hP : P ⊆ S')
    (hwP : ∀ V ∈ S', w V ≠ 0 ↔ V ∈ P) (hne : P.Nonempty) :
    ∃ f ∈ twU k F S' l, f ∉ twPow F l ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (S'.filter (fun V => ¬ (l : ℤ) ∣ D V)).card = P.card := by
  obtain ⟨f, hf, D, hD, hval, hnp⟩ := exists_mem_twU_with_prescribed_orders hFb hF hl hlk S' w hw
  obtain ⟨V₀, hV₀⟩ := hne
  refine ⟨f, hf, hnp ⟨V₀, hP hV₀, (hwP V₀ (hP hV₀)).2 hV₀⟩, D, hD, ?_⟩
  rw [ptTwBigF_filter S' w D hval]
  congr 1
  ext V
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hV, h⟩; exact (hwP V hV).1 h
  · intro h; exact ⟨hP h, (hwP V (hP h)).2 h⟩

def ptTwBigG_ind {l : ℕ} (V₁ : HPlace k F) (a : ZMod l) : HPlace k F → ZMod l :=
  fun V => if V = V₁ then a else 0

theorem ptTwBigG_sum {l : ℕ} (S' : Finset (HPlace k F)) {V₁ : HPlace k F} (h : V₁ ∈ S')
    (a : ZMod l) : ∑ V ∈ S', ptTwBigG_ind V₁ a V = a := by
  unfold ptTwBigG_ind
  rw [Finset.sum_ite_eq' S' V₁ (fun _ => a), if_pos h]

theorem ptTwBigG_two_ne {l : ℕ} (hl : 2 ≤ l) : (1 : ZMod l) ≠ 0 ∧ (-1 : ZMod l) ≠ 0 := by
  have : Fact (1 < l) := ⟨by omega⟩
  exact ⟨one_ne_zero, neg_ne_zero.2 one_ne_zero⟩

theorem ptTwBigG_two [IsAlgClosed k] (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {l : ℕ}
    (hl : 2 ≤ l) (hlk : (l : k) ≠ 0) (S' : Finset (HPlace k F)) {V₁ V₂ : HPlace k F}
    (h₁ : V₁ ∈ S') (h₂ : V₂ ∈ S') (h12 : V₁ ≠ V₂) :
    ∃ f ∈ twU k F S' l, f ∉ twPow F l ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (S'.filter (fun V => ¬ (l : ℤ) ∣ D V)).card = 2 := by
  classical
  obtain ⟨h1, hm1⟩ := ptTwBigG_two_ne hl
  let w : HPlace k F → ZMod l := fun V => ptTwBigG_ind V₁ 1 V + ptTwBigG_ind V₂ (-1) V
  have hw : ∑ V ∈ S', w V = 0 := by
    simp only [w, Finset.sum_add_distrib, ptTwBigG_sum S' h₁, ptTwBigG_sum S' h₂, add_neg_cancel]
  have hwP : ∀ V ∈ S', w V ≠ 0 ↔ V ∈ ({V₁, V₂} : Finset (HPlace k F)) := by
    intro V _
    simp only [w, ptTwBigG_ind, Finset.mem_insert, Finset.mem_singleton]
    by_cases a : V = V₁
    · subst a; simp [h12, h1]
    · by_cases b : V = V₂
      · subst b; simp [a, hm1]
      · simp [a, b]
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := ptTwBigG_gen hFb hF (by omega) hlk S' w hw {V₁, V₂}
    (by intro V hV; simp at hV; rcases hV with rfl | rfl <;> assumption) hwP ⟨V₁, by simp⟩
  refine ⟨f, hf, hnp, D, hD, ?_⟩
  rw [hc, Finset.card_pair h12]

end G
end PadicSections

end
