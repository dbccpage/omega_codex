import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldLower
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothFunctoriality
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem valid_of_withBoundary_valid
    (hvbr : ∀ (S : MarkedTriple.{u}) (F : List S.scheme.IdealSheafData), S.Valid →
      MarkedTriple.BoundaryEquiv S.boundary F → (S.withBoundary F).Valid)
    (T : MarkedTriple.{u}) (E' : List T.scheme.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv T.boundary E')
    (hV : (T.withBoundary E').Valid) : T.Valid := by
  have hBE' : MarkedTriple.BoundaryEquiv (T.withBoundary E').boundary T.boundary := hBE.symm
  have h := hvbr (T.withBoundary E') T.boundary hV hBE'
  have he : (T.withBoundary E').withBoundary T.boundary = T := MarkedTriple.withBoundary_self T
  rwa [he] at h

private theorem preIdeal_withBoundary_of_get_eq (S : MarkedTriple.{u})
    (E' : List S.scheme.IdealSheafData) (j : ℕ) (hjE : j < E'.length)
    (hj : j < S.boundary.length)
    (hget : E'.get ⟨j, hjE⟩ = S.boundary.get ⟨j, hj⟩) :
    DivisorRedStep.preIdeal (S.withBoundary E') j hjE = DivisorRedStep.preIdeal S j hj := by
  rw [DivisorRedStep.preIdeal_eq_orderComponentsIdeal (S.withBoundary E') j hjE,
    DivisorRedStep.preIdeal_eq_orderComponentsIdeal S j hj]
  exact congrArg (fun D => DivisorRedStep.orderComponentsIdeal S.ideal S.mult D) hget

private theorem lowerIdealTop_eq (S : MarkedTriple.{u}) :
    DivisorRedStep.lowerIdealTop S = S.ideal := by
  unfold DivisorRedStep.lowerIdealTop
  simp [Scheme.IdealSheafData.comap_id]

theorem withBoundary_preIdeal_baseChangeField
    {hres : BlowupRestrictsToClosedSubscheme.{u}} {hno : BlowupOfNoetherianIsNoetherian.{u}}
    (hfacts : DivisorRedStepFacts hres hno)
    (hvbr : ∀ (S : MarkedTriple.{u}) (F : List S.scheme.IdealSheafData), S.Valid →
      MarkedTriple.BoundaryEquiv S.boundary F → (S.withBoundary F).Valid) :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
        (E' : List (T.baseChange K f).scheme.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary →
          ((T.baseChange K f).withBoundary E').Valid →
            DivisorRedStep.preIdeal ((T.baseChange K f).withBoundary E') j hjE =
              (DivisorRedStep.preIdeal T j hj).comap (baseChangeFieldProj T K f) := by
  intro T hV K iK iCZ f E' hBE j hj hjE htake hV'
  have hVb : (T.baseChange K f).Valid :=
    valid_of_withBoundary_valid hvbr (T.baseChange K f) E' hBE hV'
  have hj' : j < (T.baseChange K f).boundary.length := by
    have h := congrArg List.length htake
    rw [List.length_take, List.length_take] at h
    omega
  have hget : E'.get ⟨j, hjE⟩ = (T.baseChange K f).boundary.get ⟨j, hj'⟩ :=
    get_eq_get_of_take_succ_eq E' (T.baseChange K f).boundary j htake hjE hj'
  rw [preIdeal_withBoundary_of_get_eq (T.baseChange K f) E' j hjE hj' hget]
  exact hfacts.preIdeal_baseChange T hV K f hVb j hj hj'

theorem lowerIdealTop_withBoundary_baseChangeField :
    ∀ (T : MarkedTriple.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange K f).scheme.IdealSheafData),
      DivisorRedStep.lowerIdealTop ((T.baseChange K f).withBoundary E') =
        (DivisorRedStep.lowerIdealTop T).comap (baseChangeFieldProj T K f) := by
  intro T K iK iCZ f E'
  rw [lowerIdealTop_eq, lowerIdealTop_eq, MarkedTriple.withBoundary_ideal]
  exact MarkedTriple.baseChange_ideal T K f

end Hironaka
