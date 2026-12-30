import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.FaithfulAction

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem normal_words_independent_mod_symplectic : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g) (N w : ℕ)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g (by omega) κ →
    (∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal (by omega) l) →
      RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g (by omega) κ ∧ b = 0)
        (wordCombToFreeAlgebra s) = 0 → s = 0) := by
  intro p _ _ g hg N _ κ _ s hs h0
  have hg1 : 1 ≤ g := by omega
  refine NormalWordIndependence.indep hg1 (fun a b => if a.1 = ⟨0, hg1⟩ ∨ b.1 = ⟨0, hg1⟩ then 0 else
    padicIntRepresentative p N (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
      κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b))) ?_ s hs h0
  intro a b h
  by_cases hab : a.1 = ⟨0, hg1⟩ ∨ b.1 = ⟨0, hg1⟩
  · exact absurd (if_pos hab) h
  · exact not_or.mp hab

end MagnusRankThree
end PadicSections
