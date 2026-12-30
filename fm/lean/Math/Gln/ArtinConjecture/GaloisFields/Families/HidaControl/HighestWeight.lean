import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.IntegralFormControl
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

abbrev PureTensorSpan₂ {B : Base} {D : Datum B} {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Submodule (Ql B.p) (AmbientWeightTensorSpace W) :=
  Submodule.span (Ql B.p) {x : AmbientWeightTensorSpace W | ∃ f : (i : Fac D) → TensorPowerDetModel (Ql B.p) D.N (W i.tau).m, (∀ i, f i ∈ (W i.tau).S) ∧
    x = PiTensorProduct.tprod (Ql B.p) f}

set_option maxHeartbeats 800000 in
def TensorModelIsAlgebraicForm : Prop := ∀ (B : Base) (D : Datum B) (lam : RegularWeightTuple D) (W : LowestWeightDataChoice D lam),
  ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (e : PureTensorSpan₂ W →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V),
    ArtinGalois.RCt.IsWt wt σ ∧ Function.Bijective e ∧
    ∀ γ (v v' : PureTensorSpan₂ W), (v' : AmbientWeightTensorSpace W) = WeylModulePadicRepresentation W (pPart D (iK D γ)) (v : AmbientWeightTensorSpace W) → e v' = σ γ (e v)

def IntegralFormComparisonOfWeight : Prop := TensorModelIsAlgebraicForm → IntegralFormModuleComparison
end ArtinGalois.Fam
