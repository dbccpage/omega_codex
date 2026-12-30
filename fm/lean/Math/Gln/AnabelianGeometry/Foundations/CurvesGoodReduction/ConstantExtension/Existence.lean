import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.Statements

noncomputable section

namespace PadicSections
namespace V

open B
open scoped TensorProduct

variable (K F : Type) [Field K] [Field F] [Algebra K F]

abbrev FunFieldAlgClosure : Type := AlgebraicClosure F

abbrev ConstantsAlgClosure₂ : Type := ↥(algebraicClosure K (FunFieldAlgClosure F))

abbrev ConstExtTensor : Type := ConstantsAlgClosure₂ K F ⊗[K] F

def ToConstExtFractionField [IsDomain (ConstExtTensor K F)] : F →+* FractionRing (ConstExtTensor K F) :=
  (algebraMap (ConstExtTensor K F) (FractionRing (ConstExtTensor K F))).comp
    (Algebra.TensorProduct.includeRight : F →ₐ[K] ConstExtTensor K F).toRingHom

instance isAlgClosed_constantsAlgClosure₂ : IsAlgClosed (ConstantsAlgClosure₂ K F) :=
  IsAlgClosure.isAlgClosed K

def ConstExtTensorIsDomain : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F], IsFunField K F →
    IsDomain (ConstExtTensor K F)

def ConstExtFractionIsBaseChange : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F], IsFunField K F →
    ∀ [IsDomain (ConstExtTensor K F)], IsConstExtAlong K F (ConstantsAlgClosure₂ K F) (FractionRing (ConstExtTensor K F))
      (algebraMap K (ConstantsAlgClosure₂ K F)) (ToConstExtFractionField K F)

def ConstExtFractionIsFunField : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F], IsFunField K F →
    ∀ [IsDomain (ConstExtTensor K F)], IsFunField (ConstantsAlgClosure₂ K F) (FractionRing (ConstExtTensor K F))

def FixedConstantMemBase : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F], IsFunField K F →
    ∀ [IsDomain (ConstExtTensor K F)], ∀ a : ConstantsAlgClosure₂ K F,
      (∀ s : ConstantPreservingAut₃ (ConstantsAlgClosure₂ K F) (FractionRing (ConstExtTensor K F)), (∀ x : F, s.σ (ToConstExtFractionField K F x) = ToConstExtFractionField K F x) →
        s.σ (algebraMap (ConstantsAlgClosure₂ K F) (FractionRing (ConstExtTensor K F)) a) =
          algebraMap (ConstantsAlgClosure₂ K F) (FractionRing (ConstExtTensor K F)) a) →
      a ∈ Set.range (algebraMap K (ConstantsAlgClosure₂ K F))

theorem existsAlgClosedConstantExtension_of_fraction (hD : ConstExtTensorIsDomain) (hB : ConstExtFractionIsBaseChange) (hF : ConstExtFractionIsFunField) (hX : FixedConstantMemBase) :
    ExistsAlgClosedConstantExtension := by
  intro K F _ _ _ _ hK
  have := hD K F hK
  exact ⟨ConstantsAlgClosure₂ K F, FractionRing (ConstExtTensor K F), inferInstance, inferInstance, inferInstance,
    inferInstance, algebraMap K (ConstantsAlgClosure₂ K F), ToConstExtFractionField K F, hB K F hK, hF K F hK, hX K F hK⟩

end V
end PadicSections
