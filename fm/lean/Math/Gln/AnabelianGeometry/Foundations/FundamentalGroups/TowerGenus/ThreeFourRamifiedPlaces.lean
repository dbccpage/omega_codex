import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.TwoRamifiedPlaces

noncomputable section

namespace PadicSections
namespace G

open B Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ptTwBigH_m2 {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) : (-2 : ZMod l) ≠ 0 := by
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

theorem ptTwBigH_three [IsAlgClosed k] (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {l : ℕ}
    (hl : l.Prime) (hl2 : l ≠ 2) (hlk : (l : k) ≠ 0) (S' : Finset (HPlace k F))
    {V₁ V₂ V₃ : HPlace k F} (h₁ : V₁ ∈ S') (h₂ : V₂ ∈ S') (h₃ : V₃ ∈ S') (h12 : V₁ ≠ V₂)
    (h13 : V₁ ≠ V₃) (h23 : V₂ ≠ V₃) :
    ∃ f ∈ twU k F S' l, f ∉ twPow F l ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (S'.filter (fun V => ¬ (l : ℤ) ∣ D V)).card = 3 := by
  obtain ⟨h1, -⟩ := ptTwBigG_two_ne hl.two_le
  have hm2 := ptTwBigH_m2 hl hl2
  let w : HPlace k F → ZMod l := fun V =>
    ptTwBigG_ind V₁ 1 V + ptTwBigG_ind V₂ 1 V + ptTwBigG_ind V₃ (-2) V
  have hw : ∑ V ∈ S', w V = 0 := by
    simp only [w, Finset.sum_add_distrib, ptTwBigG_sum S' h₁, ptTwBigG_sum S' h₂,
      ptTwBigG_sum S' h₃]
    ring
  have hwP : ∀ V ∈ S', w V ≠ 0 ↔ V ∈ ({V₁, V₂, V₃} : Finset (HPlace k F)) := by
    intro V _
    simp only [w, ptTwBigG_ind, Finset.mem_insert, Finset.mem_singleton]
    by_cases a : V = V₁
    · subst a; simp [h12, h13, h1]
    · by_cases b : V = V₂
      · subst b; simp [a, h23, h1]
      · by_cases c : V = V₃
        · subst c; simp [a, b, hm2]
        · simp [a, b, c]
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := ptTwBigG_gen hFb hF hl.one_lt.le hlk S' w hw {V₁, V₂, V₃}
    (by intro V hV; simp at hV; rcases hV with rfl | rfl | rfl <;> assumption) hwP ⟨V₁, by simp⟩
  refine ⟨f, hf, hnp, D, hD, ?_⟩
  rw [hc, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

theorem ptTwBigH_four [IsAlgClosed k] (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F)
    (hlk : ((2 : ℕ) : k) ≠ 0) (S' : Finset (HPlace k F))
    {V₁ V₂ V₃ V₄ : HPlace k F} (h₁ : V₁ ∈ S') (h₂ : V₂ ∈ S') (h₃ : V₃ ∈ S') (h₄ : V₄ ∈ S')
    (h12 : V₁ ≠ V₂) (h13 : V₁ ≠ V₃) (h14 : V₁ ≠ V₄) (h23 : V₂ ≠ V₃) (h24 : V₂ ≠ V₄)
    (h34 : V₃ ≠ V₄) :
    ∃ f ∈ twU k F S' 2, f ∉ twPow F 2 ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (S'.filter (fun V => ¬ ((2 : ℕ) : ℤ) ∣ D V)).card = 4 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  let w : HPlace k F → ZMod 2 := fun V =>
    ptTwBigG_ind V₁ 1 V + ptTwBigG_ind V₂ 1 V + ptTwBigG_ind V₃ 1 V + ptTwBigG_ind V₄ 1 V
  have hw : ∑ V ∈ S', w V = 0 := by
    simp only [w, Finset.sum_add_distrib, ptTwBigG_sum S' h₁, ptTwBigG_sum S' h₂,
      ptTwBigG_sum S' h₃, ptTwBigG_sum S' h₄]
    decide
  have hwP : ∀ V ∈ S', w V ≠ 0 ↔ V ∈ ({V₁, V₂, V₃, V₄} : Finset (HPlace k F)) := by
    intro V _
    simp only [w, ptTwBigG_ind, Finset.mem_insert, Finset.mem_singleton]
    by_cases a : V = V₁
    · subst a; simp [h12, h13, h14]
    · by_cases b : V = V₂
      · subst b; simp [a, h23, h24]
      · by_cases c : V = V₃
        · subst c; simp [a, b, h34]
        · by_cases d : V = V₄
          · subst d; simp [a, b, c]
          · simp [a, b, c, d]
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := ptTwBigG_gen hFb hF (by norm_num) hlk S' w hw
    {V₁, V₂, V₃, V₄}
    (by intro V hV; simp at hV; rcases hV with rfl | rfl | rfl | rfl <;> assumption) hwP
    ⟨V₁, by simp⟩
  refine ⟨f, hf, hnp, D, hD, ?_⟩
  rw [hc, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

end G
end PadicSections

end
