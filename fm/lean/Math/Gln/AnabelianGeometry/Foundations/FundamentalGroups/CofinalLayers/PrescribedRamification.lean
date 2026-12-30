import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.PicardDivisibility

noncomputable section

namespace PadicSections
namespace G

open B Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem genRigCofG_gen [IsAlgClosed k] (hFb : genRigCofPic k) (hF : IsFunField k F) {l : ℕ}
    (hl : 1 ≤ l) (hlk : (l : k) ≠ 0) (S' : Finset (HPlace k F)) (w : HPlace k F → ZMod l)
    (hw : ∑ V ∈ S', w V = 0) (P : Finset (HPlace k F)) (hP : P ⊆ S')
    (hwP : ∀ V ∈ S', w V ≠ 0 ↔ V ∈ P) (hne : P.Nonempty) :
    ∃ f ∈ twU k F S' l, f ∉ twPow F l ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (S'.filter (fun V => ¬ (l : ℤ) ∣ D V)).card = P.card := by
  obtain ⟨f, hf, D, hD, hval, hnp⟩ := exists_unit_divisor_prescribed_mod hFb hF hl hlk S' w hw
  obtain ⟨V₀, hV₀⟩ := hne
  refine ⟨f, hf, hnp ⟨V₀, hP hV₀, (hwP V₀ (hP hV₀)).2 hV₀⟩, D, hD, ?_⟩
  rw [genRigCofF_filter S' w D hval]
  congr 1
  ext V
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hV, h⟩; exact (hwP V hV).1 h
  · intro h; exact ⟨hP h, (hwP V (hP h)).2 h⟩

def genRigCofG_ind {l : ℕ} (V₁ : HPlace k F) (a : ZMod l) : HPlace k F → ZMod l :=
  fun V => if V = V₁ then a else 0

theorem genRigCofG_sum {l : ℕ} (S' : Finset (HPlace k F)) {V₁ : HPlace k F} (h : V₁ ∈ S')
    (a : ZMod l) : ∑ V ∈ S', genRigCofG_ind V₁ a V = a := by
  unfold genRigCofG_ind
  rw [Finset.sum_ite_eq' S' V₁ (fun _ => a), if_pos h]

theorem genRigCofG_two_ne {l : ℕ} (hl : 2 ≤ l) : (1 : ZMod l) ≠ 0 ∧ (-1 : ZMod l) ≠ 0 := by
  have : Fact (1 < l) := ⟨by omega⟩
  exact ⟨one_ne_zero, neg_ne_zero.2 one_ne_zero⟩

theorem genRigCofG_two [IsAlgClosed k] (hFb : genRigCofPic k) (hF : IsFunField k F) {l : ℕ}
    (hl : 2 ≤ l) (hlk : (l : k) ≠ 0) (S' : Finset (HPlace k F)) {V₁ V₂ : HPlace k F}
    (h₁ : V₁ ∈ S') (h₂ : V₂ ∈ S') (h12 : V₁ ≠ V₂) :
    ∃ f ∈ twU k F S' l, f ∉ twPow F l ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (S'.filter (fun V => ¬ (l : ℤ) ∣ D V)).card = 2 := by
  classical
  obtain ⟨h1, hm1⟩ := genRigCofG_two_ne hl
  let w : HPlace k F → ZMod l := fun V => genRigCofG_ind V₁ 1 V + genRigCofG_ind V₂ (-1) V
  have hw : ∑ V ∈ S', w V = 0 := by
    simp only [w, Finset.sum_add_distrib, genRigCofG_sum S' h₁, genRigCofG_sum S' h₂, add_neg_cancel]
  have hwP : ∀ V ∈ S', w V ≠ 0 ↔ V ∈ ({V₁, V₂} : Finset (HPlace k F)) := by
    intro V _
    simp only [w, genRigCofG_ind, Finset.mem_insert, Finset.mem_singleton]
    by_cases a : V = V₁
    · subst a; simp [h12, h1]
    · by_cases b : V = V₂
      · subst b; simp [a, hm1]
      · simp [a, b]
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := genRigCofG_gen hFb hF (by omega) hlk S' w hw {V₁, V₂}
    (by intro V hV; simp at hV; rcases hV with rfl | rfl <;> assumption) hwP ⟨V₁, by simp⟩
  refine ⟨f, hf, hnp, D, hD, ?_⟩
  rw [hc, Finset.card_pair h12]



theorem genRigCofH_m2 {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) : (-2 : ZMod l) ≠ 0 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  intro h
  have h' : ((-2 : ℤ) : ZMod l) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have h2 : (l : ℤ) ∣ 2 := by
    have := dvd_neg.2 h'
    simpa using this
  have h3 : l ∣ 2 := by exact_mod_cast h2
  have := Nat.le_of_dvd (by norm_num) h3
  have := hl.two_le
  omega

theorem genRigCofH_three [IsAlgClosed k] (hFb : genRigCofPic k) (hF : IsFunField k F) {l : ℕ}
    (hl : l.Prime) (hl2 : l ≠ 2) (hlk : (l : k) ≠ 0) (S' : Finset (HPlace k F))
    {V₁ V₂ V₃ : HPlace k F} (h₁ : V₁ ∈ S') (h₂ : V₂ ∈ S') (h₃ : V₃ ∈ S') (h12 : V₁ ≠ V₂)
    (h13 : V₁ ≠ V₃) (h23 : V₂ ≠ V₃) :
    ∃ f ∈ twU k F S' l, f ∉ twPow F l ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (S'.filter (fun V => ¬ (l : ℤ) ∣ D V)).card = 3 := by
  obtain ⟨h1, -⟩ := genRigCofG_two_ne hl.two_le
  have hm2 := genRigCofH_m2 hl hl2
  let w : HPlace k F → ZMod l := fun V =>
    genRigCofG_ind V₁ 1 V + genRigCofG_ind V₂ 1 V + genRigCofG_ind V₃ (-2) V
  have hw : ∑ V ∈ S', w V = 0 := by
    simp only [w, Finset.sum_add_distrib, genRigCofG_sum S' h₁, genRigCofG_sum S' h₂,
      genRigCofG_sum S' h₃]
    ring
  have hwP : ∀ V ∈ S', w V ≠ 0 ↔ V ∈ ({V₁, V₂, V₃} : Finset (HPlace k F)) := by
    intro V _
    simp only [w, genRigCofG_ind, Finset.mem_insert, Finset.mem_singleton]
    by_cases a : V = V₁
    · subst a; simp [h12, h13, h1]
    · by_cases b : V = V₂
      · subst b; simp [a, h23, h1]
      · by_cases c : V = V₃
        · subst c; simp [a, b, hm2]
        · simp [a, b, c]
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := genRigCofG_gen hFb hF hl.one_lt.le hlk S' w hw {V₁, V₂, V₃}
    (by intro V hV; simp at hV; rcases hV with rfl | rfl | rfl <;> assumption) hwP ⟨V₁, by simp⟩
  refine ⟨f, hf, hnp, D, hD, ?_⟩
  rw [hc, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

theorem genRigCofH_four [IsAlgClosed k] (hFb : genRigCofPic k) (hF : IsFunField k F)
    (hlk : ((2 : ℕ) : k) ≠ 0) (S' : Finset (HPlace k F))
    {V₁ V₂ V₃ V₄ : HPlace k F} (h₁ : V₁ ∈ S') (h₂ : V₂ ∈ S') (h₃ : V₃ ∈ S') (h₄ : V₄ ∈ S')
    (h12 : V₁ ≠ V₂) (h13 : V₁ ≠ V₃) (h14 : V₁ ≠ V₄) (h23 : V₂ ≠ V₃) (h24 : V₂ ≠ V₄)
    (h34 : V₃ ≠ V₄) :
    ∃ f ∈ twU k F S' 2, f ∉ twPow F 2 ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (S'.filter (fun V => ¬ ((2 : ℕ) : ℤ) ∣ D V)).card = 4 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  let w : HPlace k F → ZMod 2 := fun V =>
    genRigCofG_ind V₁ 1 V + genRigCofG_ind V₂ 1 V + genRigCofG_ind V₃ 1 V + genRigCofG_ind V₄ 1 V
  have hw : ∑ V ∈ S', w V = 0 := by
    simp only [w, Finset.sum_add_distrib, genRigCofG_sum S' h₁, genRigCofG_sum S' h₂,
      genRigCofG_sum S' h₃, genRigCofG_sum S' h₄]
    decide
  have hwP : ∀ V ∈ S', w V ≠ 0 ↔ V ∈ ({V₁, V₂, V₃, V₄} : Finset (HPlace k F)) := by
    intro V _
    simp only [w, genRigCofG_ind, Finset.mem_insert, Finset.mem_singleton]
    by_cases a : V = V₁
    · subst a; simp [h12, h13, h14]
    · by_cases b : V = V₂
      · subst b; simp [a, h23, h24]
      · by_cases c : V = V₃
        · subst c; simp [a, b, h34]
        · by_cases d : V = V₄
          · subst d; simp [a, b, c]
          · simp [a, b, c, d]
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := genRigCofG_gen hFb hF (by norm_num) hlk S' w hw
    {V₁, V₂, V₃, V₄}
    (by intro V hV; simp at hV; rcases hV with rfl | rfl | rfl | rfl <;> assumption) hwP
    ⟨V₁, by simp⟩
  refine ⟨f, hf, hnp, D, hD, ?_⟩
  rw [hc, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

end G
end PadicSections

end
