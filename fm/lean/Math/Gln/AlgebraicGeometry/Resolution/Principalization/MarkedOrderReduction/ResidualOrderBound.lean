import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSubscheme
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.ControlledTransformOrderBound
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ResidualGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem controlledTransform_orderAt_le_of_constant_order :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
          CoordinatesDef1 T.structMap Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowup π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, orderAt J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    exceptionalIdeal π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (exceptionalIdeal π Z).support, orderAt J' x' ≤ (c : ℕ∞) := by
  intro T hT Z hZsm hZsnc X' π hπ J c hJ J' hJ' x' hx'
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hT.smooth
  have hN : AlgebraicGeometry.IsNoetherian T.scheme := hT.isNoetherian
  have hLN : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have hLN' : AlgebraicGeometry.IsLocallyNoetherian X' :=
    isLocallyNoetherian_of_isBlowup π Z hπ
  have hsub : (Z.support : Set ↥T.scheme) ⊆ coSupport J c := by
    intro x hx
    exact (mem_coSupport_iff J c x).2 (hJ x hx).ge
  have hI : J ≤ Z ^ c :=
    derivations_lemma2 T.structMap Z J T.boundary hZsnc c hsub
  have hJ'eq : J' = controlledTransform π Z J c hπ hI :=
    eq_controlledTransform π Z J c hπ hI J' hJ'
  rw [hJ'eq]
  refine orderAt_controlledTransform_le_of_orderAt_image_le T.base T.structMap π Z T.boundary
    hZsnc hπ J c hI x' ?_
  have h1 : π x' ∈ (Z.support : Set ↥T.scheme) :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.1
      (by rw [← exceptionalIdeal_eq π Z]; exact hx')
  exact le_of_eq (hJ _ h1)

structure StrictTransformResidualInputs : Prop where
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
  monomial : MonomialResidualInputs.{u}

theorem OrderRedResidualInputs.of_strictTransform (h : StrictTransformResidualInputs.{u}) :
    OrderRedResidualInputs.{u} where
  controlledTransform_orderAt_le := controlledTransform_orderAt_le_of_constant_order
  strictTransform_components := h.strictTransform_components
  monomial := h.monomial

theorem isMaxOrderRedSpec_kollarRules_of_strictTransform
    (h : StrictTransformResidualInputs.{u}) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (n : ℕ) (A B : Principalization.{u})
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).maxOrderFamily A) A :=
  isMaxOrderRedSpec_kollarRules_of_residual
    (OrderRedResidualInputs.of_strictTransform h) hres n A B hspec

end Hironaka

end
