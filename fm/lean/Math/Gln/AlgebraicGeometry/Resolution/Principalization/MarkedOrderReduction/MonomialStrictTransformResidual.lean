import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupTotalTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialResidualCore
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ResidualGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialCenterGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialComponentIndexSet
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace BlowupMonomialResidual

structure Inputs : Prop where
  transformed_components :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ components T.boundary J₀,
          ∀ (hop : IsOpen (⇑(interIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            IsBlowup π (componentsIdeal T.boundary J₀ 𝒞 hop) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ components
                    (transformedBoundary π (componentsIdeal T.boundary J₀ 𝒞 hop) T.boundary)
                    (Finset.image
                      (oldIndex π (componentsIdeal T.boundary J₀ 𝒞 hop) T.boundary) J),
                  ∀ ξ' : ↥X', IsGenericPoint ξ' C' →
                    ξ' ∉ (exceptionalIdeal π
                        (componentsIdeal T.boundary J₀ 𝒞 hop)).support ∧
                      ∃ C ∈ components T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((exceptionalIdeal π
                                (componentsIdeal T.boundary J₀ 𝒞 hop)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π ξ' = ξ
  strictTransform_components :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
          CoordinatesDef1 T.structMap Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowup π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  IsComponentOf C' ((strictTransform π Z D).support : Set ↥X') →
                    ∃ (ξ' : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({ξ'} : Set ↥X') ∧
                        ξ' ∉ (exceptionalIdeal π Z).support ∧
                          IsComponentOf C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π ξ'} : Set ↥T.scheme)

theorem strictTransformResidualCoreInputs (h : Inputs.{u}) :
    StrictTransformResidualCore.Inputs.{u} where
  center_smooth := MonomialCenterGeom.center_smooth
  markedOrderReductionField1 := MonomialCenterGeom.markedOrderReductionField1
  blowup_total_transform := _root_.Hironaka.blowup_total_transform_of_valid
  components_subset_divisor_iff := _root_.Hironaka.components_subset_divisor_iff
  transformed_components := h.transformed_components
  strictTransform_components := h.strictTransform_components

theorem isMaxOrderRedSpec_kollarRules (h : Inputs.{u})
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (n : ℕ) (A B : Principalization.{u})
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).maxOrderFamily A) A :=
  StrictTransformResidualCore.isMaxOrderRedSpec_kollarRules
    (strictTransformResidualCoreInputs h) hres n A B hspec

end BlowupMonomialResidual

end Hironaka

end
