import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.GaloisModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open HE KummerReductionSourceData TruncatedWittModel Hzk

def FunctionFieldModelInclusion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ (Kt : IntermediateField K (AlgebraicClosure K)),
    FiniteDimensional K Kt → B.IsFunField X.k Kt →
    ∀ (y : K) (Fs : Finset X.k) (th : K) (Fb : Polynomial (Polynomial X.k)),
    MDb X.k y Fs th Fb → ∀ (tht : Kt) (Fbt : Polynomial (Polynomial X.k)),
    MDb X.k (algebraMap K Kt y) Fs tht Fbt →
  ∀ hP hP' : Idx X.J X.t → MvPolynomial (Fin 3) X.k,
    (∀ i, algebraMap K Kt (MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] (hP i)) =
      MvPolynomial.aeval ![algebraMap K Kt y, (LinearFactorProduct₃ (algebraMap K Kt y) Fs)⁻¹, tht] (hP' i)) →
  ∀ (hf : Facts om (qq X) Fs Fb) (hf' : Facts om (qq X) Fs Fbt),
    IsGeometricModelInclusion X om (GeoOf om hP hf) (GeoOf om hP' hf')

end WittFunctionFieldModel
end G
end PadicSections
