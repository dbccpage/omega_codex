import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements

namespace PadicSections
namespace G

open B

theorem lrh_eq_zero_of_nonneg_of_two_mul_lt (l : ℕ) (i : ℤ) (h0 : 0 ≤ i) (h : 2 * i < l) : Lrh l i = 0 := by
  unfold Lrh
  apply Int.ediv_eq_zero_of_lt <;> omega

theorem normalFormAddReduced_holds : NormalFormAddReduced := by
  intro l k F _ _ _ hl3 N E0 hr hd hoff
  classical
  let E' : ℕ → HDiv k F := fun c => if c = 1 then N.E 1 + E0 else N.E c
  have hE1 : E' 1 = N.E 1 + E0 := by simp [E']
  have hEc : ∀ c, c ≠ 1 → E' c = N.E c := fun c hc => by simp [E', hc]
  let N1 : DisjointReducedDivisorNormalForm l k F :=
    { E := E'
      red := by
        intro c V
        by_cases hc : c = 1
        · subst hc
          rw [hE1, Finsupp.add_apply]
          by_cases h0 : E0 V = 0
          · rw [h0, add_zero]; exact N.red 1 V
          · rw [hoff 1 V h0, zero_add]; exact hr V
        · rw [hEc c hc]; exact N.red c V
      deg0 := by
        intro c
        by_cases hc : c = 1
        · subst hc
          rw [hE1]
          change degHom k F (N.E 1 + E0) = 0
          rw [map_add]
          change (N.E 1).deg + E0.deg = 0
          rw [N.deg0 1, hd, add_zero]
        · rw [hEc c hc]; exact N.deg0 c
      disj := by
        intro c c' V hcc h
        by_cases hc : c = 1
        · subst hc
          rw [hEc c' (Ne.symm hcc)]
          rw [hE1, Finsupp.add_apply] at h
          by_cases h1 : N.E 1 V = 0
          · rw [h1, zero_add] at h; exact hoff c' V h
          · exact N.disj 1 c' V hcc h1
        · rw [hEc c hc] at h
          by_cases hc' : c' = 1
          · subst hc'
            rw [hE1, Finsupp.add_apply, N.disj c 1 V hcc h, zero_add]
            by_contra h0
            exact h (hoff c V h0)
          · rw [hEc c' hc']; exact N.disj c c' V hcc h
      range := by
        intro c hc
        have hc1 : c ≠ 1 := by rintro rfl; omega
        rw [hEc c hc1]; exact N.range c hc }
  have h1mem : 1 ∈ Finset.range l := Finset.mem_range.mpr (by omega)
  have key : ∀ g : ℕ → ℤ, ∑ c ∈ Finset.range l, g c • N1.E c =
      ∑ c ∈ Finset.range l, g c • N.E c + g 1 • E0 := by
    intro g
    rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem]
    have : ∑ c ∈ (Finset.range l).erase 1, g c • N1.E c =
        ∑ c ∈ (Finset.range l).erase 1, g c • N.E c := by
      apply Finset.sum_congr rfl
      intro c hc
      change g c • E' c = _
      rw [hEc c (Finset.ne_of_mem_erase hc)]
    rw [this]
    change g 1 • E' 1 + _ = _
    rw [hE1, smul_add]; abel
  refine ⟨N1, ?_, ?_, ?_⟩
  · unfold DisjointReducedDivisorNormalForm.sum
    rw [key]; simp
  · intro D j hj1 hj2
    unfold DisjointReducedDivisorNormalForm.M
    rw [key, lrh_eq_zero_of_nonneg_of_two_mul_lt l _ (by positivity) (by push_cast; omega), zero_smul, add_zero]
  · intro hne h
    apply hne
    ext V
    have hV : N1.E 1 V = 0 := by rw [h]; rfl
    change E' 1 V = 0 at hV
    rw [hE1, Finsupp.add_apply] at hV
    by_contra h1
    rw [hoff 1 V ?_ ] at h1
    · exact h1 rfl
    · intro h0; rw [h0, add_zero] at hV; exact h1 hV

end G
end PadicSections
