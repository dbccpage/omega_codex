import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Index

namespace PadicSections
namespace G

variable {l : ℕ}

def CharacterLiftingOfFree (l : ℕ) : Prop :=
  ∀ D : SdDatum l, l.Prime → freeRankFormulaByCharacters D → CgLift l D.E

theorem datum_infiniteOpenConjugates (D : SdDatum l) (hl : l.Prime) (hfr : freeRankFormulaByCharacters D)
    (h2 : ∀ d, CgD l (⊤ : Subgroup D.E) d → 2 ≤ d) (hLE : CharacterLiftingOfFree l) : InfiniteOpenConjugates D.E := by
  obtain ⟨d, hd1, hd, hH⟩ := hfr
  have hR : OpenSubgroupRankFormula l D.E := by
    refine ⟨1, d - 1, by have := h2 d hd; omega, fun H hH' c hc => ?_⟩
    have := characterCount_prime_pow_of_lifting l D.E hl D.proL (hLE D hl ⟨d, hd1, hd, hH⟩) H hH' _ (hH H hH') c hc
    simpa [Nat.add_comm] using this
  exact infiniteOpenConjugates_of_faithful cgOrb_holds cgSep_holds
    (cgFaithful_of hl D.proL hd (cgStab_holds l) (transferRankLe_holds l) cgIdx_holds hR)

theorem datum_center_trivial (D : SdDatum l) (hl : l.Prime) (hfr : freeRankFormulaByCharacters D)
    (h2 : ∀ d, CgD l (⊤ : Subgroup D.E) d → 2 ≤ d) (hLE : CharacterLiftingOfFree l) :
    ∀ w : D.E, (∀ x, w * x = x * w) → w = 1 := by
  intro w hw
  by_contra hne
  apply datum_infiniteOpenConjugates D hl hfr h2 hLE w hne ⊤ isOpen_univ
  refine Set.Finite.subset (Set.finite_singleton w) ?_
  rintro h ⟨u, -, rfl⟩
  show u * w * u⁻¹ = w
  rw [← hw u, mul_assoc, mul_inv_cancel, mul_one]

end G
end PadicSections
