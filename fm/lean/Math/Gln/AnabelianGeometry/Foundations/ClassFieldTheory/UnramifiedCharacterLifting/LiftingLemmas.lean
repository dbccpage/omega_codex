import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.FunctionToCharacter
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.PicardDivisible

namespace PadicSections
namespace G

variable {E : Type} [Field E]

theorem isOpen_of_isOpenNormalGalois₂ (N : Subgroup (GaloisClosureAutGroup E (HE.Cl E))) (hN : IsOpenNormalGalois N) :
    IsOpen (N : Set (HE.GK E)) := by
  obtain ⟨-, s, hs⟩ := hN
  let F := IntermediateField.adjoin E (s : Set (HE.Cl E))
  have : FiniteDimensional E F := by
    apply IntermediateField.finiteDimensional_adjoin
    intro a _
    exact Algebra.IsIntegral.isIntegral a
  apply Subgroup.isOpen_mono _ (IntermediateField.fixingSubgroup_isOpen F)
  intro g hg
  apply hs g
  intro a ha
  exact (IntermediateField.mem_fixingSubgroup_iff F g).mp hg a
    (IntermediateField.subset_adjoin E _ ha)

theorem isUnramifiedGeometricCharacter_pow {L : Subfield (HE.Cl E)} {r m : ℕ} {φ : HE.GK E → HE.Cl E}
    (h : IsUnramifiedGeometricCharacter (r * m) L φ) : IsUnramifiedGeometricCharacter r L (fun g => φ g ^ m) := by
  obtain ⟨h1, h2, ⟨N, hN, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ⟨N, hN, ?_⟩, ?_⟩
  · intro g hg k hk
    simp only
    rw [h1 g hg k hk, mul_pow]
  · intro g hg
    simp only
    rw [← pow_mul, mul_comm, h2 g hg]
  · intro g hg hg'
    simp only
    rw [h3 g hg hg', one_pow]
  · intro w hw g hg hi
    simp only
    rw [h4 w hw g hg hi, one_pow]

end G
end PadicSections
