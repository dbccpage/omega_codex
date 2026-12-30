import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def FibreDifferenceInKernel (p l n : ℕ) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F'),
    p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
    SaCoreField p k F → SaCoreField p k' F' → TIn p l n be mp →
    ∀ (y : F) (Z B₀ : HDiv k F), IsDivOf k F y (Z - B₀) → 0 ≤ Z →
      (∀ V, Z V = 0 ∨ B₀ V = 0) → (∀ V, B₀ V = 0 ∨ B₀ V = 1) → B₀ ≠ 0 →
      ∃ c c' : k, c ≠ c' ∧ ∃ D : HDiv k F,
        IsDivOf k F ((y - algebraMap k F c) / (y - algebraMap k F c')) D ∧
        ∃ h : (D, (0 : HDiv k F)) ∈ WGa k F n, mp ⟨_, h⟩ = 0

theorem sa_core_of_eq (p l n : ℕ) (hE : FibreDifferenceInKernel p l n) : ReducedPolesTransfer p l n := by
  intro k F k' F' _ _ _ _ _ _ be mp hp hp2 hl hlp hn hpn hF hF' hT y Z B₀ hy hZ hZB hB hB0
  obtain ⟨c, c', hcc, D, hD, h, hm⟩ :=
    hE k F k' F' be mp hp hp2 hl hlp hn hpn hF hF' hT y Z B₀ hy hZ hZB hB hB0
  refine ⟨c, c', hcc, D, hD, ?_⟩
  have h2 := hT.2.1 ⟨_, h⟩ 0 (by rw [hm]; rfl)
  have h3 := h2.2
  simpa using h3

end G
end PadicSections

end
