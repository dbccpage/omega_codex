import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackComparisonData
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.PullbackDeletion
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoDeletion
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoTrimmed
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace StepTwoSecondCall

variable (P : ℕ → Prop) (A : ℕ → Principalization.{u}) (Bl : Principalization.{u})
  (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
  (s' : MarkedBlowupData (StepTwoTrim.trimTriple S q).structMap (StepTwoTrim.trimTriple S q).ideal
      (StepTwoTrim.trimTriple S q).mult (StepTwoTrim.trimTriple S q).boundary)
  (Dt : PullbackComparison q s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
  (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
  (hftT : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (StepTwoTrim.trimTriple S q).structMap))

theorem finalTracked_comap_topMap
    (hstar : StarFacts.{u})
    (hV : S.Valid) (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (H : S.scheme.IdealSheafData) :
    MaxContactBody.finalTracked s' (H.comap q)
      = (MaxContactBody.finalTracked s H).comap Dt.topMap := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h1 : MaxContactBody.finalTracked s' (H.comap q) = s'.transport s'.length (H.comap q) := by
    rw [MaxContactBody.finalTracked_eq, MaxContactStepTwo.trackedIdeal_eq_transport]
  have h2 : MaxContactBody.finalTracked s H = s.transport s.length H := by
    rw [MaxContactBody.finalTracked_eq, MaxContactStepTwo.trackedIdeal_eq_transport]
  rw [h1, h2]
  exact (StepTwoTrim.transport_comap_topMap S q s s' Dt hstar hV hV' H).symm

include Dt in
theorem isPullbackSeq_callStepTwo
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hstar : StarFacts.{u})
    (hspec : IsDivisorRedSpec P 0 (A 0) Bl)
    (H : S.scheme.IdealSheafData)
    (hV : S.Valid) (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hO' : ∀ x : ↥(StepTwoTrim.trimTriple S q).scheme,
      orderAt (StepTwoTrim.trimTriple S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hdimU : (MaxContactStep.callTriple S s hftS
        [MaxContactBody.finalTracked s H] S.boundary.length).dim ≤ T.dim)
    (hPU : P (MaxContactStep.callTriple S s hftS
        [MaxContactBody.finalTracked s H] S.boundary.length).dim)
    (hVU : (MaxContactStep.callTriple S s hftS
        [MaxContactBody.finalTracked s H] S.boundary.length).Valid)
    (hdimU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length).dim ≤ T.dim)
    (hPU' : P (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length).dim)
    (hVU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length).Valid)
    (hsep : MaxContactStepTwo.TopSep S s S.boundary.length)
    (hsep' : MaxContactStepTwo.TopSep (StepTwoTrim.trimTriple S q) s'
      (StepTwoTrim.trimTriple S q).boundary.length) :
    IsPullbackSeq q
      (MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) (StepTwoTrim.trimTriple S q) s'
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length 0).toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) S s
        [MaxContactBody.finalTracked s H] S.boundary.length 0).toMarkedSeq.toBlowupSeq := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have htopsm : AlgebraicGeometry.Smooth Dt.topMap := PullbackComparison.smooth_topMap Dt
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) :=
    MaxContactStepTwo.smooth_proj_comp hstar S hV s s.length le_rfl
  have hft1 : MaxContactBody.finalTracked s' (H.comap q)
      = (MaxContactBody.finalTracked s H).comap Dt.topMap :=
    finalTracked_comap_topMap S q s s' Dt hstar hV hV' H
  have hlist : List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap Dt.topMap)
      [MaxContactBody.finalTracked s H] = [MaxContactBody.finalTracked s' (H.comap q)] :=
    congrArg (fun Z => [Z]) hft1.symm
  have hdrop : MarkedTriple.BoundaryEquiv
      (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap Dt.topMap)
        (List.drop S.boundary.length (s.boundary s.length)))
      (List.drop (StepTwoTrim.trimTriple S q).boundary.length (s'.boundary s'.length)) :=
    StepTwoTrim.boundaryEquiv_symm
      (StepTwoTrim.topBoundary_drop_equiv S q s s' Dt hstar hV hV')
  have e1 : ((MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
        S.boundary.length).pullbackAlong (s'.obj s'.length)
      (Dt.topMap ≫ (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
        S.boundary.length).structMap) Dt.topMap).boundary
      = List.map (fun D => D.comap Dt.topMap)
        (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
          S.boundary.length).boundary :=
    MarkedTriple.pullbackAlong_boundary _ _ _ _
  have e2 := MaxContactStep.callTriple_boundary S s hftS
    [MaxContactBody.finalTracked s H] S.boundary.length
  have e3 := MaxContactStep.callTriple_boundary (StepTwoTrim.trimTriple S q) s' hftT
    [MaxContactBody.finalTracked s' (H.comap q)] (StepTwoTrim.trimTriple S q).boundary.length
  have hbe : MarkedTriple.BoundaryEquiv
      ((MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
          S.boundary.length).pullbackAlong (s'.obj s'.length)
        (Dt.topMap ≫ (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
          S.boundary.length).structMap) Dt.topMap).boundary
      (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length).boundary := by
    rw [e1, e2, e3, hft1]
    exact StepTwoTrim.boundaryEquiv_cons hdrop
  have htake : List.take (0 + 1)
        (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length).boundary
      = List.take (0 + 1)
        ((MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
            S.boundary.length).pullbackAlong (s'.obj s'.length)
          (Dt.topMap ≫ (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
            S.boundary.length).structMap) Dt.topMap).boundary := by
    have t : [MaxContactBody.finalTracked s' (H.comap q)]
        = [(MaxContactBody.finalTracked s H).comap Dt.topMap] := congrArg (fun Z => [Z]) hft1
    rw [e1, e2, e3]
    exact t
  have hjU : 0 < (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
      S.boundary.length).boundary.length := by
    rw [e2]
    simp
  have hjU' : 0 < (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
      [MaxContactBody.finalTracked s' (H.comap q)]
      (StepTwoTrim.trimTriple S q).boundary.length).boundary.length := by
    rw [e3]
    simp
  have hOU := CallStep.orderBounded_callTriple hstar S hV hm hO s hftS
    [MaxContactBody.finalTracked s H] S.boundary.length hVU
  have hDU := CallStep.dBalanced_callTriple hstar S hV hm hO s hftS
    [MaxContactBody.finalTracked s H] S.boundary.length hVU
  have hOU' := CallStep.orderBounded_callTriple hstar (StepTwoTrim.trimTriple S q) hV' hm hO' s'
    hftT [MaxContactBody.finalTracked s' (H.comap q)]
    (StepTwoTrim.trimTriple S q).boundary.length hVU'
  have hpb := StepTwoTrim.pullback_callTriple S q s s' Dt hstar hV hV' hftS hftT hsm
    [MaxContactBody.finalTracked s H] S.boundary.length
    (StepTwoTrim.trimTriple S q).boundary.length
  have hEb : List.append
        (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap Dt.topMap)
          [MaxContactBody.finalTracked s H])
        (List.drop (StepTwoTrim.trimTriple S q).boundary.length (s'.boundary s'.length))
      = (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length).boundary :=
    (congrArg (fun L => List.append L
      (List.drop (StepTwoTrim.trimTriple S q).boundary.length (s'.boundary s'.length)))
      hlist).trans e3.symm
  have hEqFinal :
      ((MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
          S.boundary.length).pullbackAlong (s'.obj s'.length)
        (Dt.topMap ≫ (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
          S.boundary.length).structMap) Dt.topMap).withBoundary
        (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length).boundary
      = MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length :=
    ((congrArg (fun L =>
        ((MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
            S.boundary.length).pullbackAlong (s'.obj s'.length)
          (Dt.topMap ≫ (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
            S.boundary.length).structMap) Dt.topMap).withBoundary L) hEb).symm.trans hpb).trans
      (congrArg (fun E => MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT E
        (StepTwoTrim.trimTriple S q).boundary.length) hlist)
  have hVtr : ∀ W : MarkedTriple.{u},
      W = MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length → W.Valid := by
    intro W hW
    subst hW
    exact hVU'
  have hPtr : ∀ W : MarkedTriple.{u},
      W = MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length → P W.dim := by
    intro W hW
    subst hW
    exact hPU'
  have hOtr : ∀ W : MarkedTriple.{u},
      W = MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length → W.OrderBounded := by
    intro W hW
    subst hW
    exact hOU'
  have hjtr : ∀ W : MarkedTriple.{u},
      W = MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length → 0 < W.boundary.length := by
    intro W hW
    subst hW
    exact hjU'
  have hDtr : ∀ W : MarkedTriple.{u},
      W = MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length →
      ∀ hft : AlgebraicGeometry.LocallyOfFiniteType W.structMap, W.DBalanced hft := by
    intro W hW hft
    subst hW
    exact CallStep.dBalanced_callTriple hstar (StepTwoTrim.trimTriple S q) hV' hm hO' s' hftT
      [MaxContactBody.finalTracked s' (H.comap q)]
      (StepTwoTrim.trimTriple S q).boundary.length hVU'
  have inner0 := @IsDivisorRedSpec.smooth_pullback P 0 (A 0) Bl hspec
    (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H] S.boundary.length)
    hVU hPU hOU hDU hjU (s'.obj s'.length)
    (Dt.topMap ≫ (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
      S.boundary.length).structMap) Dt.topMap (PullbackComparison.smooth_topMap Dt) rfl
    (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
      [MaxContactBody.finalTracked s' (H.comap q)]
      (StepTwoTrim.trimTriple S q).boundary.length).boundary
    hbe htake (hVtr _ hEqFinal) (hPtr _ hEqFinal) (hOtr _ hEqFinal) (hDtr _ hEqFinal _)
    (hjtr _ hEqFinal)
  have hp : Dt.topMap ≫ (MaxContactStep.callTriple S s hftS
        [MaxContactBody.finalTracked s H] S.boundary.length).structMap
      = (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length).structMap :=
    (congrArg (fun mm => Dt.topMap ≫ mm)
        (MaxContactStep.callTriple_structMap S s hftS
          [MaxContactBody.finalTracked s H] S.boundary.length)).trans
      ((StepTwoTrim.topMap_comp_structMap S q s s' Dt).trans
        (MaxContactStep.callTriple_structMap (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length).symm)
  have hI : (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
        S.boundary.length).ideal.comap Dt.topMap
      = (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length).ideal :=
    (congrArg (fun J => J.comap Dt.topMap)
        (CallStep.ideal_callTriple S s hftS
          [MaxContactBody.finalTracked s H] S.boundary.length)).trans
      ((StepTwoTrim.tunedTop_comap_topMap S q s s' Dt hstar hV hV' hftS hftT hsm).trans
        (CallStep.ideal_callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length).symm)
  have hm2 : (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
        S.boundary.length).mult
      = (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length).mult :=
    (MaxContactStep.callTriple_mult S s hftS
        [MaxContactBody.finalTracked s H] S.boundary.length).trans
      (MaxContactStep.callTriple_mult (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length).symm
  have inner : IsPullbackSeq Dt.topMap
      (A 0 (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
          [MaxContactBody.finalTracked s' (H.comap q)]
          (StepTwoTrim.trimTriple S q).boundary.length)).toBlowupSeq
      (A 0 (MaxContactStep.callTriple S s hftS [MaxContactBody.finalTracked s H]
          S.boundary.length)).toBlowupSeq :=
    isPullbackSeq_congr_markedData (A 0) _ _ _ _ Dt.topMap _ _ _ _ _ _ _ _ hp hI hm2 rfl inner0
  have hjlist : 0 < ([MaxContactBody.finalTracked s H] ++
      (s.boundary s.length).drop S.boundary.length).length := by simp
  have hjlist' : 0 < ([MaxContactBody.finalTracked s' (H.comap q)] ++
      (s'.boundary s'.length).drop (StepTwoTrim.trimTriple S q).boundary.length).length := by simp
  obtain ⟨hmk, heq, -⟩ := CallStep.callStep_eq_concat hstar hinv T P A Bl 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s
    [MaxContactBody.finalTracked s H] S.boundary.length hftS hdimU hPU hVU hjlist
    (StepTwoBaseChange₂.sep_take_of_topSep S s S.boundary.length hsep)
  obtain ⟨hmk', heq', -⟩ := CallStep.callStep_eq_concat hstar hinv T P A Bl 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) (StepTwoTrim.trimTriple S q) hV' hm hO' s'
    [MaxContactBody.finalTracked s' (H.comap q)] (StepTwoTrim.trimTriple S q).boundary.length
    hftT hdimU' hPU' hVU' hjlist'
    (StepTwoBaseChange₂.sep_take_of_topSep (StepTwoTrim.trimTriple S q) s'
      (StepTwoTrim.trimTriple S q).boundary.length hsep')
  rw [heq, heq']
  exact isPullbackSeq_concat_marked_two q s _ s' _ hinv Dt
    (inner.nonemptyPullbackComparison.some.toData)

include Dt in
def callStepTwoComparison
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hstar : StarFacts.{u})
    (hspec : IsDivisorRedSpec P 0 (A 0) Bl)
    (H : S.scheme.IdealSheafData)
    (hV : S.Valid) (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hO' : ∀ x : ↥(StepTwoTrim.trimTriple S q).scheme,
      orderAt (StepTwoTrim.trimTriple S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hdimU : (MaxContactStep.callTriple S s hftS
        [MaxContactBody.finalTracked s H] S.boundary.length).dim ≤ T.dim)
    (hPU : P (MaxContactStep.callTriple S s hftS
        [MaxContactBody.finalTracked s H] S.boundary.length).dim)
    (hVU : (MaxContactStep.callTriple S s hftS
        [MaxContactBody.finalTracked s H] S.boundary.length).Valid)
    (hdimU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length).dim ≤ T.dim)
    (hPU' : P (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length).dim)
    (hVU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length).Valid)
    (hsep : MaxContactStepTwo.TopSep S s S.boundary.length)
    (hsep' : MaxContactStepTwo.TopSep (StepTwoTrim.trimTriple S q) s'
      (StepTwoTrim.trimTriple S q).boundary.length) :
    PullbackComparison q
      (MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) (StepTwoTrim.trimTriple S q) s'
        [MaxContactBody.finalTracked s' (H.comap q)]
        (StepTwoTrim.trimTriple S q).boundary.length 0).toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) S s
        [MaxContactBody.finalTracked s H] S.boundary.length 0).toMarkedSeq.toBlowupSeq :=
  (IsPullbackSeq.nonemptyPullbackComparison
    (isPullbackSeq_callStepTwo (P := P) (A := A) (Bl := Bl) (S := S) (q := q)
      (s := s) (s' := s') (Dt := Dt) (hftS := hftS) (hftT := hftT)
      (hinv := hinv) (T := T) (hstar := hstar) (hspec := hspec) (H := H)
      (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hO' := hO')
      (hdimU := hdimU) (hPU := hPU) (hVU := hVU)
      (hdimU' := hdimU') (hPU' := hPU') (hVU' := hVU')
      (hsep := hsep) (hsep' := hsep'))).some

end StepTwoSecondCall

end Hironaka

end
