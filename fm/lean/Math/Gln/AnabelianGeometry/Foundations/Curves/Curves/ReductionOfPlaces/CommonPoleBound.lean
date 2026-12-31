import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.Additivity

noncomputable section

namespace PadicSections
namespace K

open B V

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem RPlaceX_deg_nonneg (h1 : ∀ W : HPlace K L, W.deg = 1) {X : HDiv K L}
    (hX : ∀ W, 0 ≤ X W) : 0 ≤ HDiv.deg X := by
  rw [RPlaceK_deg_eq h1]
  exact Finset.sum_nonneg fun W _ => hX W

theorem RPlaceX_div_one : IsDivOf K L (1 : L) 0 := fun V t _ => by simp

theorem RPlaceX_one_mem {X : HDiv K L} (hX : ∀ W, 0 ≤ X W) : (1 : L) ∈ LSp X := by
  rw [CPMove_mem]
  refine inL_of_le_of_inL (D := 0) (fun W => hX W) ?_
  intro V t _
  simp

theorem RPlaceX_bound [IsAlgClosed K] (hF : IsFunField K L) (S : Finset L) :
    ∃ X : HDiv K L, (∀ W, 0 ≤ X W) ∧ ∀ s ∈ S, s ∈ LSp X := by
  classical
  have hB := CBaseT_base K L hF
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun W => le_refl _, fun s hs => absurd hs (Finset.notMem_empty s)⟩
  | insert a S _ ih =>
    obtain ⟨X, hX, hXS⟩ := ih
    by_cases ha : a = 0
    · refine ⟨X, hX, fun s hs => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · rw [ha]; exact Submodule.zero_mem _
      · exact hXS s hs
    obtain ⟨D, hD⟩ := hB.2.2.1 a ha
    set P := PadicSections.O.DivisorPolePart₂ D with hP
    have hPW : ∀ W, P W = max (-(D W)) 0 := fun W => by
      rw [hP]; unfold PadicSections.O.DivisorPolePart₂; rw [Finsupp.mapRange_apply]
    refine ⟨X + P, fun W => ?_, fun s hs => ?_⟩
    · rw [Finsupp.add_apply, hPW]; have := hX W; omega
    rcases Finset.mem_insert.1 hs with rfl | hs
    · rw [CPMove_mem]
      refine PadicSections.O.inL_of_isDivOf_of_add_nonneg₂ hD (fun W => ?_)
      rw [Finsupp.add_apply, hPW]; have := hX W; omega
    · have h := hXS s hs
      rw [CPMove_mem] at h ⊢
      exact inL_of_le_of_inL (fun W => by
        rw [Finsupp.add_apply, hPW]; omega) h

end

end K
end PadicSections
