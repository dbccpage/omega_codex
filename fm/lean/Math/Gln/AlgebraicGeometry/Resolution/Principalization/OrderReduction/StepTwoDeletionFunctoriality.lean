import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.SmoothBaseChangeDescent
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoLoopBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoSecondCall
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoTrimmed
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrackedHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MaxContactFunctor

theorem isPullbackSeq_stepTwo_trimTriple
    (hstar : _root_.Hironaka.StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (Bl : Principalization.{u})
    (hspec : ∀ i : ℕ, IsDivisorRedSpec P i (A i) Bl)
    (hshift : IsDivisorShiftSpec P A)
    (T : MarkedTriple.{u}) (hPT : P T.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdimS : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (hHsnc : CoordinatesDef2 S.structMap [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hdim' : (StepTwoTrim.trimTriple S q).dim ≤ T.dim)
    (hH' : ∀ [AlgebraicGeometry.LocallyOfFiniteType (StepTwoTrim.trimTriple S q).structMap],
      IsAdmissibleHypersurface (StepTwoTrim.trimTriple S q).base
        (StepTwoTrim.trimTriple S q).structMap (StepTwoTrim.trimTriple S q).ideal
        (StepTwoTrim.trimTriple S q).mult (H.comap q))
    (hH'snc : CoordinatesDef2 (StepTwoTrim.trimTriple S q).structMap [H.comap q]) :
    IsPullbackSeq q
      (MaxContactBody.stepTwo hinv T (fun S₀ _ i => A i S₀)
        (StepTwoTrim.trimTriple S q) (H.comap q)).toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv T (fun S₀ _ i => A i S₀) S H).toMarkedSeq.toBlowupSeq := by
  have hcnt : StepTwoTrim.survCount S q S.boundary.length
      = (StepTwoTrim.trimTriple S q).boundary.length := StepTwoTrim.survCount_length S q
  have Dt0 := StepTwoTrim.loopPullback P hmono A Bl hspec hshift hstar hinv T hPT S q hV hO
    hdimS hV' hdim' S.boundary.length le_rfl
  rw [hcnt] at Dt0
  have hftS : AlgebraicGeometry.LocallyOfFiniteType
      ((StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length).proj
        (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length).length ≫ S.structMap) :=
    MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar S hV _ _ le_rfl
  have hftT : AlgebraicGeometry.LocallyOfFiniteType
      ((StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.trimTriple S q).boundary.length).proj
        (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.trimTriple S q).boundary.length).length
        ≫ (StepTwoTrim.trimTriple S q).structMap) :=
    MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar (StepTwoTrim.trimTriple S q) hV' _ _
      le_rfl
  have hF := StepTwoBaseChange₂.stepTwoLoopInvariant_stepTwoLoopSeq hstar hinv P hmono A Bl hspec T hPT S
    hV hO hdimS H hHsnc S.boundary.length le_rfl
  have hF' := StepTwoBaseChange₂.stepTwoLoopInvariant_stepTwoLoopSeq hstar hinv P hmono A Bl hspec T hPT
    (StepTwoTrim.trimTriple S q) hV' (StepTwoBaseChange₂.orderAt_pbTriple_le S q hV hO) hdim' (H.comap q)
    hH'snc (StepTwoTrim.trimTriple S q).boundary.length le_rfl
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hO' : ∀ x : ↥(StepTwoTrim.trimTriple S q).scheme,
      orderAt (StepTwoTrim.trimTriple S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
    StepTwoBaseChange₂.orderAt_pbTriple_le S q hV hO
  have hdimU : (MaxContactStep.callTriple S
      (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) hftS
      [MaxContactBody.finalTracked (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    hstar.callTriple_dim_le hV _ hftS _ _ hdimS
  have hPU : P (MaxContactStep.callTriple S
      (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) hftS
      [MaxContactBody.finalTracked (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) H]
      S.boundary.length).dim := hmono _ _ hdimU hPT
  have hsncU : CoordinatesDef2
      ((StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length).proj
        (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length).length ≫ S.structMap)
      ([MaxContactBody.finalTracked (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) H] ++
        List.drop S.boundary.length
          ((StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length).boundary
            (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length).length)) := by
    simpa [MaxContactBody.finalTracked_eq] using
      orderReduction_lemma14 hstar S hV hO H (@hH hV.locallyOfFiniteType)
        (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) hF.2.2 _ le_rfl
  have hVU := MaxContactStepTwo.valid_callTriple hstar S hV
    (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) hftS
    [MaxContactBody.finalTracked (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) H]
    S.boundary.length hsncU
  have hdimU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q)
      (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.trimTriple S q).boundary.length) hftT
      [MaxContactBody.finalTracked (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.trimTriple S q).boundary.length) (H.comap q)]
      (StepTwoTrim.trimTriple S q).boundary.length).dim ≤ T.dim :=
    hstar.callTriple_dim_le hV' _ hftT _ _ hdim'
  have hPU' : P (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q)
      (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.trimTriple S q).boundary.length) hftT
      [MaxContactBody.finalTracked (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.trimTriple S q).boundary.length) (H.comap q)]
      (StepTwoTrim.trimTriple S q).boundary.length).dim := hmono _ _ hdimU' hPT
  have hsncU' : CoordinatesDef2
      ((StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.trimTriple S q).boundary.length).proj
        (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.trimTriple S q).boundary.length).length
        ≫ (StepTwoTrim.trimTriple S q).structMap)
      ([MaxContactBody.finalTracked (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.trimTriple S q).boundary.length) (H.comap q)] ++
        List.drop (StepTwoTrim.trimTriple S q).boundary.length
          ((StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
            (StepTwoTrim.trimTriple S q).boundary.length).boundary
            (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
              (StepTwoTrim.trimTriple S q).boundary.length).length)) := by
    simpa [MaxContactBody.finalTracked_eq] using
      orderReduction_lemma14 hstar (StepTwoTrim.trimTriple S q) hV'
        (StepTwoBaseChange₂.orderAt_pbTriple_le S q hV hO) (H.comap q) (@hH' hV'.locallyOfFiniteType)
        (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
          (StepTwoTrim.trimTriple S q).boundary.length) hF'.2.2 _ le_rfl
  have hVU' := MaxContactStepTwo.valid_callTriple hstar (StepTwoTrim.trimTriple S q) hV'
    (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
      (StepTwoTrim.trimTriple S q).boundary.length) hftT
    [MaxContactBody.finalTracked (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
      (StepTwoTrim.trimTriple S q).boundary.length) (H.comap q)]
    (StepTwoTrim.trimTriple S q).boundary.length hsncU'
  have hsep : MaxContactStepTwo.TopSep S
      (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length) S.boundary.length := hF.1
  have hsep' : MaxContactStepTwo.TopSep (StepTwoTrim.trimTriple S q)
      (StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
        (StepTwoTrim.trimTriple S q).boundary.length)
      (StepTwoTrim.trimTriple S q).boundary.length := hF'.1
  simp only [MaxContactStep.stepTwo_eq_callStep]
  exact StepTwoSecondCall.isPullbackSeq_callStepTwo (P := P) (A := A) (Bl := Bl) (S := S) (q := q)
    (s := StepTwoBaseChange₂.stepTwoLoopSeq hinv T A S S.boundary.length)
    (s' := StepTwoBaseChange₂.stepTwoLoopSeq hinv T A (StepTwoTrim.trimTriple S q)
      (StepTwoTrim.trimTriple S q).boundary.length)
    (Dt := Dt0) (hftS := hftS) (hftT := hftT) (hinv := hinv) (T := T) (hstar := hstar)
    (hspec := hspec 0) (H := H) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hO' := hO')
    (hdimU := hdimU) (hPU := hPU) (hVU := hVU) (hdimU' := hdimU') (hPU' := hPU') (hVU' := hVU')
    (hsep := hsep) (hsep' := hsep')

theorem isPullbackSeq_stepTwo_trimTriple_of_ne_top
    (hstar : _root_.Hironaka.StarFacts.{u})
    (_hin : _root_.Hironaka.OrderRed.CorrectnessInputs)
    (_hMC : _root_.Hironaka.StepTwoBaseChange₂.TunedMaxContactInvariant.{u})
    (_hAdm : _root_.Hironaka.StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (Bl : Principalization.{u})
    (hspec : ∀ i : ℕ, IsDivisorRedSpec P i (A i) Bl)
    (hshift : IsDivisorShiftSpec P A)
    (T T' : MarkedTriple.{u}) (hPT : P T.dim) (hPT' : P T'.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdimS : S.dim ≤ T.dim)
    (_hlive : ∀ D ∈ S.boundary, D ≠ ⊤)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (hHsnc : CoordinatesDef2 S.structMap [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hdim' : (StepTwoTrim.trimTriple S q).dim ≤ T'.dim)
    (hH' : ∀ [AlgebraicGeometry.LocallyOfFiniteType (StepTwoTrim.trimTriple S q).structMap],
      IsAdmissibleHypersurface (StepTwoTrim.trimTriple S q).base
        (StepTwoTrim.trimTriple S q).structMap (StepTwoTrim.trimTriple S q).ideal
        (StepTwoTrim.trimTriple S q).mult (H.comap q))
    (hH'snc : CoordinatesDef2 (StepTwoTrim.trimTriple S q).structMap [H.comap q]) :
    IsPullbackSeq q
      (MaxContactBody.stepTwo hinv T' (lowerFamily A T')
        (StepTwoTrim.trimTriple S q) (H.comap q)).toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv T (lowerFamily A T) S H).toMarkedSeq.toBlowupSeq := by
  rcases le_total T.dim T'.dim with hle | hle
  · rw [stepTwo_lowerFamily_congr hstar hinv A T T' hle S hV hdimS H]
    exact isPullbackSeq_stepTwo_trimTriple hstar hinv P hmono A Bl hspec hshift T' hPT' S hV hO
      (le_trans hdimS hle) H hH hHsnc q hV' hdim' hH' hH'snc
  · rw [stepTwo_lowerFamily_congr hstar hinv A T' T hle (StepTwoTrim.trimTriple S q) hV' hdim'
      (H.comap q)]
    exact isPullbackSeq_stepTwo_trimTriple hstar hinv P hmono A Bl hspec hshift T hPT S hV hO hdimS
      H hH hHsnc q hV' (le_trans hdim' hle) hH' hH'snc

end MaxContactFunctor

end Hironaka

end
