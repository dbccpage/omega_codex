import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.TwistedFixedStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.TransportStatements

noncomputable section

namespace PadicSections
namespace G

open HE

def NormalizerStableFieldExists : Prop :=
  ∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E (HE.Cl E) → ∀ x : GaloisClosureAutGroup E (HE.Cl E), x ∈ GeometricAutSubgroup p E (HE.Cl E) →
      ∀ N : Subgroup (GaloisClosureAutGroup E (HE.Cl E)), IsOpenNormalGalois N →
        ∃ (L : Subfield (HE.Cl E)) (_ : ClosureConstantField (K := E) p ≤ L),
          (∀ a : E, algebraMap E (HE.Cl E) a ∈ L) ∧
          (∃ T : Set (HE.Cl E), T.Finite ∧ L = Subfield.closure
            (Set.range (algebraMap E (HE.Cl E)) ∪ (ClosureConstantField (K := E) p : Set (HE.Cl E)) ∪ T)) ∧
          (∀ g : HE.GK E, g ∈ GeometricSpanWith p N x ↔ g ∈ GeometricGroupOfSubfield L) ∧
          ∀ s : HE.GK E, (∀ h : HE.GK E, h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x) →
            ∀ z : HE.Cl E, s z ∈ L ↔ z ∈ L

def TwistedFixedCharsOfStableField : Prop := KummerPicardCorrespondence → TwistedFixedPicardTorsionBound → NormalizerStableFieldExists → TwistedFixedCharsBounded

end G
end PadicSections

end
