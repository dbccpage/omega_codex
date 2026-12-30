import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.TorsionReduction.LoweringAtOnePlace

namespace PadicSections
namespace Z

open B

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem RTorsInjNS_E_greedy (hfin : ∀ D : B.HDiv K F, FiniteDimensional K (LSp D))
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : B.HDiv K F, IsDivOf K F f D)
    (hunif : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) (hdeg : ∀ V : HPlace K F, V.deg = 1)
    (S : Set (HPlace K F)) (hS : S.Infinite) (K0 : B.HDiv K F) :
    ∀ n : ℕ, n ≤ Module.finrank K (LSp K0) → ∃ s : Finset (HPlace K F), (↑s : Set _) ⊆ S ∧
      s.card = n ∧
      Module.finrank K (LSp (K0 - ∑ W ∈ s, Finsupp.single W (1 : ℤ))) + n =
        Module.finrank K (LSp K0) := by
  classical
  intro n
  induction n with
  | zero => intro _; exact ⟨∅, by simp, rfl, by rw [Finset.sum_empty, sub_zero, add_zero]⟩
  | succ n ih =>
    intro hn
    obtain ⟨s, hsS, hsc, hsl⟩ := ih (by omega)
    obtain ⟨W, hWS, hWs, hWl⟩ := RTorsInjNS_B_step hfin hdiv hunif hdeg S hS s
      (K0 - ∑ W ∈ s, Finsupp.single W (1 : ℤ)) (by omega)
    refine ⟨insert W s, ?_, by rw [Finset.card_insert_of_notMem hWs, hsc], ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hWS hsS
    · rw [Finset.sum_insert hWs, add_comm (Finsupp.single W (1 : ℤ)), ← sub_sub]
      omega

end Z
end PadicSections
