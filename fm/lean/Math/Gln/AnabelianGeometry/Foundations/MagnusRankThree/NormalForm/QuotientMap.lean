import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Existence
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

noncomputable abbrev SymplecticQuotientMap (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) :=
  RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g hg κ ∧ b = 0)

section
variable (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))

theorem symplecticQuotientMap_adaptedSymplecticElement : SymplecticQuotientMap p N g hg κ (adaptedSymplecticElement p N g hg κ) = 0 := by
  rw [SymplecticQuotientMap, RingQuot.mkRingHom_rel (r := fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g hg κ ∧ b = 0)
    (x := adaptedSymplecticElement p N g hg κ) (y := 0) ⟨rfl, rfl⟩, map_zero]

theorem isHomogeneousNormalImage_symplecticQuotientMap (e : List (SL g)) :
    IsHomogeneousNormalImage hg (SymplecticQuotientMap p N g hg κ) e.length (SymplecticQuotientMap p N g hg κ (freeAlgebraWord e)) :=
  isHomogeneousNormalImage_freeAlgebraWord hg (SymplecticQuotientMap p N g hg κ)
    (fun a b => if a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩ then 0 else
      padicIntRepresentative p N (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
        κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b)))
    (fun _ _ h => if_pos h) (symplecticQuotientMap_adaptedSymplecticElement p N g hg κ) e

variable (hU : ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) →
  SymplecticQuotientMap p N g hg κ (wordCombToFreeAlgebra s) = 0 → s = 0)
include hU

theorem normalForm_eq_of_symplecticQuotientMap_eq (e : List (SL g)) (r : IntWordComb (SL g)) (hr : ∀ l ∈ r.support, SNormal hg l)
    (hq : SymplecticQuotientMap p N g hg κ (wordCombToFreeAlgebra r) = SymplecticQuotientMap p N g hg κ (freeAlgebraWord e)) :
    rankThreeNormalForm p N g hg κ e = r := by
  have h : ∃ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) ∧
      RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g hg κ ∧ b = 0)
        (freeAlgebraWord e) =
      RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g hg κ ∧ b = 0)
        (wordCombToFreeAlgebra s) := ⟨r, hr, hq.symm⟩
  rw [rankThreeNormalForm, dif_pos h]
  obtain ⟨hs1, hs2⟩ := h.choose_spec
  refine sub_eq_zero.mp (hU _ (fun l hl => ?_) ?_)
  · rcases Finset.mem_union.mp (Finsupp.support_sub hl) with h' | h'
    · exact hs1 l h'
    · exact hr l h'
  · rw [wordCombToFreeAlgebra_sub, map_sub, hq]
    exact sub_eq_zero.mpr hs2.symm

theorem normalForm_spec_symplecticQuotientMap (e : List (SL g)) :
    (∀ l ∈ (rankThreeNormalForm p N g hg κ e).support, SNormal hg l) ∧
    SymplecticQuotientMap p N g hg κ (wordCombToFreeAlgebra (rankThreeNormalForm p N g hg κ e)) = SymplecticQuotientMap p N g hg κ (freeAlgebraWord e) ∧
    M3Homog e.length (rankThreeNormalForm p N g hg κ e) := by
  obtain ⟨r, hr1, hr2, hr3⟩ := isHomogeneousNormalImage_symplecticQuotientMap p N g hg κ e
  rw [normalForm_eq_of_symplecticQuotientMap_eq p N g hg κ hU e r hr1 hr3]
  exact ⟨hr1, hr3, hr2⟩

theorem normalForm_eq_single_of_normal (e : List (SL g)) (he : SNormal hg e) :
    rankThreeNormalForm p N g hg κ e = Finsupp.single e 1 := by
  refine normalForm_eq_of_symplecticQuotientMap_eq p N g hg κ hU e _ (fun l hl => ?_) ?_
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]; exact he
  · rw [wordCombToFreeAlgebra_single, one_smul]

end

end MagnusRankThree
end PadicSections
