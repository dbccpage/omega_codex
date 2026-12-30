import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions

namespace PadicSections
namespace G

def UnramifiedCharLiftAtClosure : Prop :=
  ∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E (HE.Cl E) → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E (HE.Cl E),
      x ∈ GeometricAutSubgroup p E (HE.Cl E) → ∀ N : Subgroup (GaloisClosureAutGroup E (HE.Cl E)), IsOpenNormalGalois N →
        ∀ χ : GeometricSpanWith p N x →* Multiplicative (ZMod r), IsUnramifiedCharModPrime p r N x χ →
          ∀ c : ℕ, ∀ hc : 1 ≤ c, ∃ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)),
            IsUnramifiedCharModPrimePow p r c N x ψ ∧ ∀ h : GeometricSpanWith p N x,
              ZMod.castHom (dvd_pow_self r (Nat.one_le_iff_ne_zero.mp hc)) (ZMod r)
                (Multiplicative.toAdd (ψ h)) = Multiplicative.toAdd (χ h)

def UnramifiedCharLiftTransport : Prop := UnramifiedCharLiftAtClosure → UnramifiedCharLifting

def GeneratedGroupIsGeomGroup : Prop :=
  ∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E (HE.Cl E) → ∀ x : GaloisClosureAutGroup E (HE.Cl E), x ∈ GeometricAutSubgroup p E (HE.Cl E) →
      ∀ N : Subgroup (GaloisClosureAutGroup E (HE.Cl E)), IsOpenNormalGalois N →
        ∃ (L : Subfield (HE.Cl E)) (_ : ClosureConstantField (K := E) p ≤ L),
          (∀ a : E, algebraMap E (HE.Cl E) a ∈ L) ∧
          (∃ T : Set (HE.Cl E), T.Finite ∧ L = Subfield.closure
            (Set.range (algebraMap E (HE.Cl E)) ∪ (ClosureConstantField (K := E) p : Set (HE.Cl E)) ∪ T)) ∧
          ∀ g : HE.GK E, g ∈ GeometricSpanWith p N x ↔ g ∈ GeometricGroupOfSubfield L

def OpenSubgroupContainsOpenNormal : Prop :=
  ∀ (E : Type) [Field E] (N' : Subgroup (HE.GK E)), IsOpen (N' : Set (HE.GK E)) →
    ∃ N'' : Subgroup (GaloisClosureAutGroup E (HE.Cl E)), IsOpenNormalGalois N'' ∧ N'' ≤ N'

end G
end PadicSections
