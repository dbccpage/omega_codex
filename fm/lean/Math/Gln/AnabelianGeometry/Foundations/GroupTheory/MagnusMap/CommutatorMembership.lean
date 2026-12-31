import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.GradedAction
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.StandardRightFactor

noncomputable section

open scoped commutatorElement

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open NrLE

theorem std_commutator_mem_of_length_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type} [LinearOrder X] (x : X → G) :
    ∀ (n : ℕ) (w : List X), w ≠ [] → w.length ≤ n → standardCommutatorAux x n w ∈ ClosedLowerCentralTerm G w.length := by
  intro n
  induction n with
  | zero => intro w hw hl; exact absurd (List.length_eq_zero_iff.mp (by omega)) hw
  | succ n ih =>
    intro w hw hl
    match w, hw, hl with
    | [a], _, _ => simp only [standardCommutatorAux]; exact mem_closedLowerCentralSeries_one _
    | a :: b :: t, _, hl =>
      have h2 : 2 ≤ (a :: b :: t).length := by simp
      obtain ⟨hs1, hs2⟩ := LyndonMinimalSplit.split_bounds (a :: b :: t) h2
      set w := a :: b :: t with hwdef
      have hA : w.take (LyndonWordBrackets.split w) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hB : w.drop (LyndonWordBrackets.split w) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hlA : (w.take (LyndonWordBrackets.split w)).length = LyndonWordBrackets.split w := by simp; omega
      have hlB : (w.drop (LyndonWordBrackets.split w)).length = w.length - LyndonWordBrackets.split w := by simp
      have iA := ih _ hA (by omega)
      have iB := ih _ hB (by omega)
      rw [hlA] at iA; rw [hlB] at iB
      have hc := commutator_mem_closedLowerCentralSeries_add (by omega) (by omega) iA iB
      rw [show LyndonWordBrackets.split w + (w.length - LyndonWordBrackets.split w) = w.length by omega,
        commutatorElement_def] at hc
      rw [hwdef]; simp only [standardCommutatorAux]; rw [← hwdef]; exact hc

theorem std_commutator_mem_holds : StandardCommutatorMemLowerCentral := by
  intro G _ _ _ X _ x w hw
  exact std_commutator_mem_of_length_le x w.length w hw le_rfl

end GenusZeroPrimeToP
end G
end PadicSections
