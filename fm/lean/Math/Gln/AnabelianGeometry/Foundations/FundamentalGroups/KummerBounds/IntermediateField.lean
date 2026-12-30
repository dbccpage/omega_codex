import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.Residues.RiemannRochForForms

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

abbrev intermediateConstantsAlgebra {K F T : Type} [Field K] [Field F] [Algebra K F] [Field T] [Algebra F T]
    (M : IntermediateField F T) : Algebra K M :=
  ((algebraMap F M).comp (algebraMap K F)).toAlgebra

def KummerRootOrderDvdIntermediate : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
    (S : Set (HPlace K F)), IsAlgClosed K → IsFunField K F → IsAlgClosed E →
    Algebra.IsAlgebraic F E → l.Prime → (l : K) ≠ 0 → S.Finite →
    ∀ M : IntermediateField F (twT K F E l S), FiniteDimensional F M →
    ∀ (y : twT K F E l S) (f : M), y ^ l = (f : twT K F E l S) → f ≠ 0 →
      letI : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
      ∀ D : HDiv K M, IsDivOf K M f D → ∀ W : HPlace K M,
        (¬ ∃ V ∈ S, W.1.comap (algebraMap F M) = V.1) → (l : ℤ) ∣ D W

def intermediatePlacesOver {K F T : Type} [Field K] [Field F] [Algebra K F] [Field T] [Algebra F T]
    (S : Set (HPlace K F)) (M : IntermediateField F T) :
    letI := intermediateConstantsAlgebra (K := K) M
    Set (HPlace K M) :=
  letI := intermediateConstantsAlgebra (K := K) M
  {W | ∃ V ∈ S, W.1.comap (algebraMap F M) = V.1}

theorem isFunField_intermediateField {K F T : Type} [Field K] [Field F] [Algebra K F] [Field T] [Algebra F T]
    (hK : IsAlgClosed K) (hF : IsFunField K F) (M : IntermediateField F T)
    [FiniteDimensional F M] :
    letI := intermediateConstantsAlgebra (K := K) M
    IsFunField K M := by
  letI := intermediateConstantsAlgebra (K := K) M
  haveI : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq' rfl
  exact isFunField_of_finiteDimensional₅ hF

theorem genus_intermediateField {K F T : Type} [Field K] [Field F] [Algebra K F] [Field T] [Algebra F T]
    (hK : IsAlgClosed K) (hF : IsFunField K F) (M : IntermediateField F T)
    [FiniteDimensional F M] :
    letI := intermediateConstantsAlgebra (K := K) M
    ∃ g : ℕ, IsGenus K M g := by
  letI := intermediateConstantsAlgebra (K := K) M
  exact PadicSections.K.exists_isGenus_of_isFunField K M (isFunField_intermediateField hK hF M)

end UltralimitFunctionField
end G
end PadicSections
