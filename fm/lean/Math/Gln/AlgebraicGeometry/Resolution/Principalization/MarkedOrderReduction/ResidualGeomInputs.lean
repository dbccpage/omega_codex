import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSubscheme
import Gln.AlgebraicGeometry.Resolution.Charts.ExceptionalNondegeneracy
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIsoChart
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MaxOrderRedCorrect
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialChartFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialComponentsGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialPart
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSplitFlat
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialUnique
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.OrderBounded
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqDimBoundProof
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

structure MonomialResidualInputs : Prop where
  card_lt_dim :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J : Finset (Fin T.boundary.length)),
        (components T.boundary J).Nonempty → J.card < schemeDim T.scheme
  center_smooth :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ components T.boundary J,
          ∀ (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((componentsIdeal T.boundary J 𝒞 hop).subschemeι ≫ T.structMap)
  markedOrderReductionField1 :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ components T.boundary J,
          ∀ (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            CoordinatesDef1 T.structMap (componentsIdeal T.boundary J 𝒞 hop) T.boundary
  blowup_total_transform :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
          CoordinatesDef1 T.structMap Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowup π Z →
              ∀ D ∈ T.boundary, ∀ (x' : ↥X'),
                ∃ (U' : X'.Opens) (ε : ℕ),
                  x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                    (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                      (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme) ⊆
                        (D.support : Set ↥T.scheme)) ∧
                    (D.comap π).comap U'.ι =
                      (strictTransform π Z D).comap U'.ι *
                        (exceptionalIdeal π Z).comap U'.ι ^ ε
  components_subset_divisor_iff :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ components T.boundary J,
          ∀ (i : Fin T.boundary.length),
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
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
                  ∀ (ξ' : ↥X'), IsGenericPoint ξ' C' →
                    ξ' ∉ (exceptionalIdeal π (componentsIdeal T.boundary J₀ 𝒞 hop)).support ∧
                      ∃ C ∈ components T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((exceptionalIdeal π
                                (componentsIdeal T.boundary J₀ 𝒞 hop)).support :
                                  Set ↥X')) ∧
                            ∀ (ξ : ↥T.scheme), IsGenericPoint ξ C → π ξ' = ξ
  stratum_smooth :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J : Finset (Fin T.boundary.length)),
        AlgebraicGeometry.Smooth ((interIdeal T.boundary J).subschemeι ≫ T.structMap)
  orderAt_comap_off_exceptional :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData),
        IsBlowup π Z →
          ∀ x' ∉ (exceptionalIdeal π Z).support,
            ∀ (A : T.scheme.IdealSheafData), orderAt (A.comap π) x' = orderAt A (π x')
  orderAt_boundary_eq_one :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ D ∈ T.boundary, ∀ x ∈ D.support, orderAt D x = 1

theorem monomialGeomInputs_of_residual (hR : MonomialResidualInputs.{u}) :
    MonomialGeomInputs.{u} where
  card_lt_dim := hR.card_lt_dim
  flat_comap_center := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 hop
    exact Hironaka.flat_comap_center T hT Y k' q g hT' J 𝒞 h𝒞 hop
  center_smooth := hR.center_smooth
  markedOrderReductionField1 := hR.markedOrderReductionField1
  center_support := by
    intro T hT J 𝒞 h𝒞 hop
    exact Hironaka.componentsIdeal_support_eq_sUnion T hT J 𝒞 h𝒞 hop
  blowup_total_transform := hR.blowup_total_transform
  flat_components_down := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact Hironaka.flat_components_down T hT Y k' q g hT' J C' hC'
  flat_components_up := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact Hironaka.flat_components_up T hT Y k' q g hT' J C hC y hy
  smooth_components_down := by
    intro T hT Y q h hsm hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullbackGen Y T.base q h).Valid := by
      rw [MarkedTriple.pullbackGen_eq_pullbackAlong]
      exact hV
    have e : pullbackGenIndex T Y T.base q h = pullbackAlongIndex T Y q h := by
      funext j
      apply Fin.ext
      rw [pullbackGenIndex_val, pullbackAlongIndex_val]
    have hC'' : C' ∈ components (T.pullbackGen Y T.base q h).boundary
        (Finset.image (pullbackGenIndex T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact Hironaka.flat_components_down T hT Y T.base q h hV' J C' hC''
  smooth_components_up := by
    intro T hT Y q h hsm hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullbackGen Y T.base q h).Valid := by
      rw [MarkedTriple.pullbackGen_eq_pullbackAlong]
      exact hV
    have e : pullbackGenIndex T Y T.base q h = pullbackAlongIndex T Y q h := by
      funext j
      apply Fin.ext
      rw [pullbackGenIndex_val, pullbackAlongIndex_val]
    obtain ⟨C', hC'mem, hyC', hgen⟩ :=
      Hironaka.flat_components_up T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, hyC', hgen⟩
    rw [← e]
    exact hC'mem
  components_disjoint := by
    intro T hT J C hC C' hC' hne
    exact Hironaka.components_disjoint_of_smooth T J (hR.stratum_smooth T hT J) C C' hC hC' hne
  components_finite := by
    intro T hT J
    exact Hironaka.components_finite T hT J
  components_subset_divisor_iff := hR.components_subset_divisor_iff
  transformed_components := hR.transformed_components
  level_schemeDim_le := by
    intro T hT s i hi
    have h := MarkedTriple.level_dim_le Hironaka.seqDimBound hT s i hi
    rwa [MarkedTriple.level_dim] at h
  stratum_smooth := hR.stratum_smooth
  level_valid := by
    intro T hT s i hi
    exact MarkedTriple.Valid.level Hironaka.effectiveCartierNoComponent hT s i hi
  orderAt_bounded := by
    intro T hT I hI
    exact Hironaka.exists_orderAt_le T hT I hI
  orderAt_comap_off_exceptional := hR.orderAt_comap_off_exceptional
  orderAt_boundary_eq_one := hR.orderAt_boundary_eq_one
  sUnion_isOpen := by
    intro T hT J 𝒞 h𝒞
    exact Hironaka.isOpen_preimage_sUnion_components T hT J (hR.stratum_smooth T hT J) 𝒞 h𝒞
  withBoundary_valid := by
    intro T hT E' hE
    apply MarkedTriple.validBoundaryReplacement <;> assumption

structure OrderRedResidualInputs : Prop where
  controlledTransform_orderAt_le :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
          CoordinatesDef1 T.structMap Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowup π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, orderAt J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    exceptionalIdeal π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (exceptionalIdeal π Z).support, orderAt J' x' ≤ (c : ℕ∞)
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

theorem geomInputs_of_residual (hR : OrderRedResidualInputs.{u}) : GeomInputs.{u} where
  maxContactTransport := Hironaka.maxContactTransport
  exceptional_components_not_subset := by
    intro T hT Z hZsm hZsnc X' π hπ J c hord J' htr C' hC'
    have := hT.charZero
    have := hT.smooth
    have := hT.isNoetherian
    have := Hironaka.isLocallyNoetherian_of_isBlowup π Z hπ
    refine Hironaka.controlledTransform_not_subset_support T.structMap Z T.boundary hZsnc π hπ
      J c hord J' htr C' hC'.1 hC'.2.1 ?_
    intro S hirr hsub hsup
    exact hC'.2.2 S hirr hsup hsub
  orderAt_baseChange := by
    intro T hT L hL hLz f I y
    have := hT.charZero
    have := hT.smooth
    exact Hironaka.orderAt_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) I y
  controlledTransform_orderAt_le := hR.controlledTransform_orderAt_le
  splitting_baseChange := by
    intro T hT L hL hLz f hV M N hs
    exact Hironaka.isMonomialSplitting_comap_of_flat
      (CategoryTheory.Limits.pullback.fst T.structMap (specMapField T.base L f)) hs
  splitting_smooth_pullback := by
    intro T hT Y q h hsm hq hV M N hs
    exact Hironaka.isMonomialSplitting_comap_of_smooth h hs
  splitting_exists := by
    intro T hT
    have := hT.charZero
    have := hT.smooth
    have := hT.locallyOfFiniteType
    have := hT.quasiCompact
    have := hT.isNoetherian
    exact Hironaka.exists_isMonomialSplitting T.structMap T.boundary hT.snc T.ideal
      hT.nonzeroOnComponents
  splitting_unique := by
    intro T hT M N M' N' hs hs'
    have := hT.charZero
    have := hT.smooth
    have := hT.locallyOfFiniteType
    have := hT.quasiCompact
    have := hT.isNoetherian
    exact Hironaka.isMonomialSplitting_unique T.structMap T.boundary hT.snc
      hT.nonzeroOnComponents hs hs'
  strictTransform_components := hR.strictTransform_components
  monomialInputs := monomialGeomInputs_of_residual hR.monomial

theorem isMaxOrderRedSpec_kollarRules_of_residual (hR : OrderRedResidualInputs.{u})
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (n : ℕ) (A B : Principalization.{u})
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).maxOrderFamily A) A :=
  MaxOrderRed.isMaxOrderRedSpec_kollarRules (geomInputs_of_residual hR) hres n A B hspec

end Hironaka

end
