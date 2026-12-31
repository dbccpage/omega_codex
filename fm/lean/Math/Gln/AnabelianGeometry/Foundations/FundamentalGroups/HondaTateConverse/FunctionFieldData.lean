import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.Defs
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

namespace PadicSections
namespace G

open Classical B FunctionFieldLFunctionRoots

section ConvA

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] [∀ v : HPlace ka K, Fintype (PlaceResidueField ka K v)]

def IsIdeleReduction (pi : HPlace ka K → Kˣ) (rd : Ide ka K →* DivisorUnitIdele (HPlace ka K) (PlaceResidueField ka K)) : Prop :=
  ∀ (x : Ide ka K) (v : HPlace ka K),
    v.1.valuation ((x : HPlace ka K → Kˣ) v : K)
        = v.1.valuation (pi v : K) ^ (Multiplicative.toAdd (rd x).1 v) ∧
    ∀ a : v.1, (a : K) = ((x : HPlace ka K → Kˣ) v : K) * (pi v : K) ^ (-(Multiplicative.toAdd (rd x).1 v)) →
      IsLocalRing.residue v.1 a = ((rd x).2 v : PlaceResidueField ka K v)

def tameHeckeCharacters {Om : Type} [Field Om] (rd : Ide ka K →* DivisorUnitIdele (HPlace ka K) (PlaceResidueField ka K)) :
    Set (DivisorUnitIdele (HPlace ka K) (PlaceResidueField ka K) →* Omˣ) :=
  letI : ∀ v : HPlace ka K, Algebra ka (PlaceResidueField ka K v) := fun v => PlaceResidueAlgebra v
  {ch | (∃ M : Finset (HPlace ka K), IsHecke M (ch.comp rd)) ∧
    ∃ n : ℕ, ¬ ringChar ka ∣ n ∧ IsTrivialInDegreeZero (F := ka) (ch ^ n)}

end ConvA

def IdeleReductionExists : Prop :=
  ∀ (ka K : Type) [Field ka] [Fintype ka] [Field K] [Algebra ka K]
    [∀ v : HPlace ka K, Fintype (PlaceResidueField ka K v)], IsFunField ka K →
    ∀ pi : HPlace ka K → Kˣ, (∀ v, IsUnif v (pi v : K)) →
      ∃ rd, IsIdeleReduction pi rd ∧ Function.Surjective rd

def FunctionFieldGivesAbelianData : Prop :=
  ∀ (ka K : Type) [Field ka] [Fintype ka] [Field K] [Algebra ka K]
    [∀ v : HPlace ka K, Fintype (PlaceResidueField ka K v)], IsFunField ka K →
    ∀ g : ℕ, IsGenus ka K (g : ℤ) → ∀ l : ℕ, ∀ _ : Fact l.Prime, l ≠ ringChar ka →
    ∀ pi : HPlace ka K → Kˣ, (∀ v, IsUnif v (pi v : K)) → ∀ rd, IsIdeleReduction pi rd →
    letI : ∀ v : HPlace ka K, Algebra ka (PlaceResidueField ka K v) := fun v => PlaceResidueAlgebra v
    ∃ A : IdeleCharacterData ka (PadicAlgCl l) (HPlace ka K) (PlaceResidueField ka K),
      (A.CC : Set (DivisorUnitIdele (HPlace ka K) (PlaceResidueField ka K) →* (PadicAlgCl l)ˣ)) = tameHeckeCharacters rd ∧
      A.g = g ∧ IsWeaklyAdmissibleCharData A

def AbelianDataTwist : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A A' : IdeleCharacterData F Om Pl R), A.ps = A'.ps → A.g = A'.g → A.P = A'.P → A.s = A'.s →
    ∀ Th : A.CC ≃* A'.CC,
      (∀ (ch : A.CC) (u : (y : Pl) → (R y)ˣ),
        ((Th ch : A'.CC) : DivisorUnitIdele Pl R →* Omˣ) (1, u) = (ch : DivisorUnitIdele Pl R →* Omˣ) (1, u)) →
      (∀ (ch : A.CC) (y : Pl), ideleCharLocalComponent (ch : DivisorUnitIdele Pl R →* Omˣ) y = 1 →
        ((Th ch : A'.CC) : DivisorUnitIdele Pl R →* Omˣ) (Multiplicative.ofAdd (Finsupp.single y 1), 1)
          = (ch : DivisorUnitIdele Pl R →* Omˣ) (Multiplicative.ofAdd (Finsupp.single y 1), 1)) →
      IsWeaklyAdmissibleCharData A → IsWeaklyAdmissibleCharData A'

end G
end PadicSections
