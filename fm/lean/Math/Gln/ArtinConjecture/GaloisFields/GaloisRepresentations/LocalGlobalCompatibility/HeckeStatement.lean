import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.Statement

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.HeckeWeakInduction
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

def SpectralNormLtOneExtension : Prop := ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) (z : y.Kb),
  spectralNorm x.K x.Kb (e.b.symm z) < 1 ↔ spectralNorm y.K y.Kb z < 1

def HeckeCharWeakInduction : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ), D.SatisfiesStandingConditions → D.S0p →
    IsOfFinOrder η → A.IsDescE η D.K φ → A.ExactAE η φ →
    ∀ (_ : NumberField ↥(D.K ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.K ⊔ A.M) 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ),
      ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ (A.psiEta η) → IsWeakAutomorphicInduction₃ χ φ

def CompositumDegreeEqP : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) [NumberField ↥(D.K ⊔ A.M)],
  letI := (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
  FiniteDimensional D.K ↥(D.K ⊔ A.M) ∧ Module.finrank D.K ↥(D.K ⊔ A.M) = B.p

def HeckeCharacterReduction : Prop := SpectralNormLtOneExtension → ArtinGalois.Fam.DescentLocalParameters.PHk
def WeakInductionParameterReduction : Prop := HeckeCharWeakInduction → ArtinGalois.Fam.DescentLocalParameters.PWk
def HeckeWeakInductionReduction : Prop := ArtinGalois.Fam.InductionLocalCompatibility.LocInd → HeckeCharWeakInduction
end ArtinGalois.Fam.HeckeWeakInduction
