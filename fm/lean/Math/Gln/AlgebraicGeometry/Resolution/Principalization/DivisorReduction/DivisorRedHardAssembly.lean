import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCLiftHypersurface
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.MarkedOrderMonotone
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.AmbientTowerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCenterFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCenterFunctoriality
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedDegenerateTop
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldTopCompat
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedGoingUpOne
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShapeInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepHard
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedTwisted
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpPackage
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpTwisted
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem lowerIdealTop_eq (T : MarkedTriple.{u}) :
    DivisorRedStep.lowerIdealTop T = T.ideal := by
  show T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal
  exact Scheme.IdealSheafData.comap_id _

private theorem orderAt_le_of_orderBounded (T : MarkedTriple.{u}) (hOB : T.OrderBounded) :
    ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) := hOB

private theorem isDBalanced_of_dBalanced (T : MarkedTriple.{u}) (hV : T.Valid)
    (hDB : T.DBalanced hV.locallyOfFiniteType) :
    ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsDBalanced T.base T.structMap T.ideal T.mult := by
  intro _
  exact hDB

private theorem goingUpPkg_top_of_dBalanced (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (hlift : DivisorReductionDef2.{u})
    (T : MarkedTriple.{u}) (hV : T.Valid) (hDB : T.DBalanced hV.locallyOfFiniteType)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (hVlow : (DivisorRedStep.lowerTop T j hj).Valid)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters) :
    DivisorRedStep.GoingUpPkg hres hno T j hj (DivisorRedStep.lowerIdealTop T)
      (DivisorRedStep.lowerBdryTop T) s hpr s.length := by
  have hbalTop : IsDBalanced T.base T.structMap (DivisorRedStep.lowerIdealTop T) T.mult := by
    rw [lowerIdealTop_eq]
    exact hDB
  have hE₀ : CoordinatesDef2 T.structMap (DivisorRedStep.lowerBdryTop T) := by
    rw [DivisorRedStep.lowerBdryTop_eq]
    exact hV.snc
  have hjE : j < (DivisorRedStep.lowerBdryTop T).length := by
    rw [DivisorRedStep.lowerBdryTop_eq]
    exact hj
  have hget : (DivisorRedStep.lowerBdryTop T)[j]'hjE = T.boundary[j]'hj := by
    simp [DivisorRedStep.lowerBdryTop_eq T]
  have hlen : ((DivisorRedStep.lowerBdryTop T).eraseIdx j).length = T.boundary.length - 1 := by
    rw [DivisorRedStep.lowerBdryTop_eq]
    simp [List.length_eraseIdx, hj]
  have htrunc : List.take (T.boundary.length - 1) ((DivisorRedStep.lowerBdryTop T).eraseIdx j)
      = (DivisorRedStep.lowerBdryTop T).eraseIdx j := by
    rw [← hlen, List.take_length]
  exact DivisorRedStep.goingUpPkg_of_le hres hno T j hj (DivisorRedStep.lowerIdealTop T)
    (DivisorRedStep.lowerBdryTop T) s hpr hbalTop hV.one_le_mult hVlow hlift hE₀ hjE hget
    htrunc s.length le_rfl

theorem divisorRedStepHard_of_laws (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) : DivisorRedStepHard hres hno := by
  have hlift : DivisorReductionDef2.{u} := coordinates_lemma10
  exact
    { isMarked_pushedTop := by
        intro T hV hOB hDB j hj hZ hVlow inst s hpr
        have := inst
        exact DivisorRedStep.isMarked_pushedTop_of_preIdeal_eq_top hres hno hlift T hV
          (orderAt_le_of_orderBounded T hOB) (isDBalanced_of_dBalanced T hV hDB) j hj hZ hVlow s hpr
      isMarked_pushedPre := by
        intro T hV hOB hDB j hj hZ hb hVlow inst s hpr
        have := inst
        exact DivisorRedStep.isMarked_prepend_pushedPre hres hno hlift T hV
          (orderAt_le_of_orderBounded T hOB) (isDBalanced_of_dBalanced T hV hDB) j hj hZ hb hVlow
          s hpr
          (smooth_subschemeι_preIdeal_comp T hV j hj)
          (divisorReduction_lemma14 T hV j hj)
          (support_preIdeal_subset_coSupport T hV j hj)
          (exists_mul_pow_preIdeal_eq_ideal T hV j hj)
          (DivisorRedStep.isOpen_preimage_support_preIdeal T j hj
            (DivisorRedStep.preIdealBoundaryCompat_of_valid T hV j hj))
      valid_lowerPre := by
        intro T hV hOB hDB j hj hZ
        exact DivisorRedStep.valid_lowerPre_of_twisted T hV hOB hDB j hj hZ
      orderAt_ctrlIdeal_le_top := by
        intro T hV hOB hDB j hj hZ hVlow inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact orderAt_ctrlIdeal_le T.base T.structMap T.ideal T.mult T.boundary
          (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
            (DivisorRedStep.lowerBdryTop T) s hpr)
          (DivisorRedStep.isMarked_pushedTop_of_preIdeal_eq_top hres hno hlift T hV
            (orderAt_le_of_orderBounded T hOB) (isDBalanced_of_dBalanced T hV hDB) j hj hZ hVlow
            s hpr)
          (orderAt_le_of_orderBounded T hOB) i
          (by rw [DivisorRedStep.pushed_length]; exact hi) x
      orderAt_ctrlIdeal_le_pre := by
        intro T hV hOB hDB j hj hZ hb hVlow inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact orderAt_ctrlIdeal_le T.base T.structMap T.ideal T.mult T.boundary
          (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
            (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
              (DivisorRedStep.lowerBdryPre T j hj) s hpr))
          (DivisorRedStep.isMarked_prepend_pushedPre hres hno hlift T hV
            (orderAt_le_of_orderBounded T hOB) (isDBalanced_of_dBalanced T hV hDB) j hj hZ hb hVlow
            s hpr
            (smooth_subschemeι_preIdeal_comp T hV j hj)
            (divisorReduction_lemma14 T hV j hj)
            (support_preIdeal_subset_coSupport T hV j hj)
            (exists_mul_pow_preIdeal_eq_ideal T hV j hj)
            (DivisorRedStep.isOpen_preimage_support_preIdeal T j hj
              (DivisorRedStep.preIdealBoundaryCompat_of_valid T hV j hj)))
          (orderAt_le_of_orderBounded T hOB) i
          (by rw [BlowupData.prepend_length, DivisorRedStep.pushed_length]; exact hi) x
      coSupport_inter_ker_eq_empty_top := by
        intro T hV hOB hDB j hj hZ hVlow inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.locallyOfFiniteType
        have hpkg := goingUpPkg_top_of_dBalanced hres hno hlift T hV hDB j hj hVlow s hpr
        exact DivisorRedStep.coSupport_inter_ker_eq_empty_top hres hno T j hj s hpr
          (fun i hi => hpkg.divCtrl i hi) hempty
      coSupport_inter_ker_eq_empty_pre := by
        intro T hV hOB hDB j hj hZ hb hVlow inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.locallyOfFiniteType
        obtain ⟨U₀, hU, hsupp, hbalPre, hinv⟩ :=
          DivisorRedStep.exists_opens_goingUpInv_pre hres hno hlift T hV
            (orderAt_le_of_orderBounded T hOB) (isDBalanced_of_dBalanced T hV hDB) j hj hZ hb hVlow
            s hpr
            (smooth_subschemeι_preIdeal_comp T hV j hj)
            (divisorReduction_lemma14 T hV j hj)
            (support_preIdeal_subset_coSupport T hV j hj)
            (exists_mul_pow_preIdeal_eq_ideal T hV j hj)
            (DivisorRedStep.isOpen_preimage_support_preIdeal T j hj
              (DivisorRedStep.preIdealBoundaryCompat_of_valid T hV j hj))
        exact DivisorRedStep.coSupport_inter_ker_eq_empty_pre hres hno T j hj hb s hpr
          (fun i hi => (hinv s.length le_rfl).divCtrl i hi)
          (DivisorRedStep.ctrlIdeal_prepend_pushedPre_one hres hno T j hj hb s hpr) hempty
      isPullbackSeq_ambientTower := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact ambientTower_flatBaseChange_prune hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      isStrictPullbackSeq_ambientTower := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact ambientTower_flatBaseChange_strict hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      comap_ctrlIdeal_top := by
        intro T hV hOB hDB j hj hZ hVlow inst s hpr i hi
        have := inst
        exact DivisorRedStep.comap_ctrlIdeal_pushedTop_of_preIdeal_eq_top hres hno hlift T hV
          (orderAt_le_of_orderBounded T hOB) (isDBalanced_of_dBalanced T hV hDB) j hj hZ hVlow
          s hpr i hi
      comap_ctrlIdeal_pre := by
        intro T hV hOB hDB j hj hZ hb hVlow inst s hpr i hi
        have := inst
        exact DivisorRedStep.comap_ctrlIdeal_prepend_pushedPre hres hno hlift T hV
          (orderAt_le_of_orderBounded T hOB) (isDBalanced_of_dBalanced T hV hDB) j hj hZ hb hVlow
          s hpr
          (smooth_subschemeι_preIdeal_comp T hV j hj)
          (divisorReduction_lemma14 T hV j hj)
          (support_preIdeal_subset_coSupport T hV j hj)
          (exists_mul_pow_preIdeal_eq_ideal T hV j hj)
          (DivisorRedStep.isOpen_preimage_support_preIdeal T j hj
            (DivisorRedStep.preIdealBoundaryCompat_of_valid T hV j hj))
          i hi
      preIdeal_baseChange := by
        intro T hV L _ _ f hV' j hj hj'
        exact preIdeal_baseChangeField T hV L f hV' j hj hj'
      preIdeal_pullbackAlong := by
        intro T hV Y q h _ hq hV' j hj hj'
        exact preIdeal_pullbackAlong_of_smooth T hV Y q h hq hV' j hj hj'
      preIdeal_eq_top_of_imageIdeal := by
        intro T hV j hj J hm hlow hpush
        exact DivisorRedStep.preIdeal_eq_top_of_imageIdeal T hV j hj J hm hlow hpush }

end Hironaka

end
