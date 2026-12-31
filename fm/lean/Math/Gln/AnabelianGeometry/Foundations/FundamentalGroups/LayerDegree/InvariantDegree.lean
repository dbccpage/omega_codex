import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerDegree.FixedGenerators

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
  (S : Set (HPlace K F)) (j : ℕ)

abbrev LayerInClosure : IntermediateField F E := (FrattiniLayerField K F E l j S).map (twT K F E l S).val

def LayerDegreeOnClosure (a : E) : ℕ :=
  open Classical in if h : a ∈ twT K F E l S then layerDegree₂ K F E l j S ⟨a, h⟩ else 0

theorem layerDegreeOnClosure_coe (y : twT K F E l S) : LayerDegreeOnClosure K F E l S j (y : E) = layerDegree₂ K F E l j S y := by
  unfold LayerDegreeOnClosure; rw [dif_pos y.2]

abbrev LayerEquivInClosure : FrattiniLayerField K F E l j S ≃ₐ[F] LayerInClosure K F E l S j :=
  IntermediateField.equivMap (FrattiniLayerField K F E l j S) (twT K F E l S).val

theorem layerEquivInClosure_coe (z : FrattiniLayerField K F E l j S) :
    ((LayerEquivInClosure K F E l S j z : LayerInClosure K F E l S j) : E) = ((z : twT K F E l S) : E) := rfl

theorem isGalois_frattiniLayerField : IsGalois F (FrattiniLayerField K F E l j S) := by
  cases j with
  | zero =>
    rw [frattiniLayerField_zero]
    infer_instance
  | succ t => exact k5_galF K F E l t S

theorem layerInClosure_finite_isGalois_finrank_eq (hf : FiniteDimensional F (FrattiniLayerField K F E l j S)) :
    FiniteDimensional F (LayerInClosure K F E l S j) ∧ IsGalois F (LayerInClosure K F E l S j) ∧
      Module.finrank F (LayerInClosure K F E l S j) = Module.finrank F (FrattiniLayerField K F E l j S) := by
  haveI := isGalois_frattiniLayerField K F E l S j
  refine ⟨LinearEquiv.finiteDimensional (LayerEquivInClosure K F E l S j).toLinearEquiv,
    IsGalois.of_algEquiv (LayerEquivInClosure K F E l S j), ?_⟩
  exact (LayerEquivInClosure K F E l S j).toLinearEquiv.finrank_eq.symm

theorem layerDegreeOnClosure_algEquiv_apply (σ : LayerInClosure K F E l S j ≃ₐ[F] LayerInClosure K F E l S j) (y : LayerInClosure K F E l S j) :
    LayerDegreeOnClosure K F E l S j ((σ y : LayerInClosure K F E l S j) : E) = LayerDegreeOnClosure K F E l S j (y : E) := by
  let e := LayerEquivInClosure K F E l S j
  let τ : FrattiniLayerField K F E l j S ≃ₐ[F] FrattiniLayerField K F E l j S := (e.trans σ).trans e.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  have h1 : σ (e z) = e (τ z) := by simp [τ]
  rw [h1, layerEquivInClosure_coe, layerEquivInClosure_coe, layerDegreeOnClosure_coe, layerDegreeOnClosure_coe]
  unfold layerDegree₂
  rw [dif_pos (τ z).2, dif_pos z.2]
  letI : Algebra K (FrattiniLayerField K F E l j S) := ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F (FrattiniLayerField K F E l j S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact fdeg_aut_apply (τ.restrictScalars K) z

end UltralimitFunctionField
end G
end PadicSections
