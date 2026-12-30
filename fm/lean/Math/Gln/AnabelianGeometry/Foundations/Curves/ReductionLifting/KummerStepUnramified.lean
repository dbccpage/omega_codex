import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.ReducedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V IntermediateField

theorem natCast_ne_zero_of_isClosedEquicharValuedField {E : Type} [Field E] {O : ValuationSubring E} (hE : IsClosedEquicharRankOneValuedField E O)
    (l : ℕ) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) : (l : E) ≠ 0 := by
  intro h
  apply hl0
  rw [ringChar.spec] at h ⊢
  rw [← hE.2.2.2.2]
  exact h

theorem isUnramifiedOffPlaces_of_kummer {E F'' F' : Type} [Field E] [IsAlgClosed E] [Field F''] [Field F']
    [Algebra E F''] [Algebra E F'] [Algebra F'' F'] [IsScalarTower E F'' F']
    [FiniteDimensional F'' F'] (hF : IsFunField E F'') (l : ℕ) (hl : l.Prime)
    (hlE : (l : E) ≠ 0) (T : Set (HPlace E F'')) (f : F'') (hf : IsDivisorDivisibleOff T l f) (y : F')
    (hy : y ^ l = algebraMap F'' F' f) (hgen : IntermediateField.adjoin F'' ({y} : Set F') = ⊤) :
    IsUnramifiedOffPlaces T F' := by
  intro W V hV hWV t ht
  obtain ⟨-, D, hD, hdv⟩ := hf
  let C : KummerCover E F'' l f := ⟨F', y, hy, hgen, isFunField_of_finiteDimensional₅ hF⟩
  exact kummerUnramified_of kummerCoverDegree_holds E F'' hF l f D V hlE hl.one_lt.le hD (hdv V hV) C W hWV.symm t ht

end G
end PadicSections
