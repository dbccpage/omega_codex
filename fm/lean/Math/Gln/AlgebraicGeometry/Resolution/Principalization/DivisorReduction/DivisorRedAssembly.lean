import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldLower
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedLowerStage
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedNonSurjBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedPushforward
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRule
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShape
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShiftIndex
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShiftSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepEasy
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace DivisorRedStep

structure DivisorRedInputs (hres : BlowupRestrictsToClosedSubscheme.{u}) : Prop where
  trivial_of_coSupport_empty :
    ∀ (L : Principalization.{u}) (j : ℕ) (T : MarkedTriple.{u}), T.Valid →
      j < T.boundary.length →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          ((T.pullbackAlong Y q h).withBoundary E').Valid →
          (coSupport T.ideal T.mult).Nonempty →
          coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
          ∀ (B' : BlowupSeq Y), B'.length = 0 →
            IsPullbackSeq h B' (((kollarRules hres).divisorFamily L j T).toBlowupSeq)
  baseChange : BaseChangeFacts.{u}
  smoothImpliesFlat : SmoothImpliesFlat.{u}
  degenerateTransversal : DegenerateTransversalFacts.{u}
  fieldFacts : DivisorRedFieldFacts.{u}
  shiftFacts : ShiftFacts.{u}
  fieldLower : FieldLowerFacts.{u}
  core : DivisorRedStepCore hres blowupOfNoetherianIsNoetherian
  shapeFacts : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian

theorem DivisorRedInputs.toFacts {hres : BlowupRestrictsToClosedSubscheme.{u}}
    (hin : DivisorRedInputs hres) :
    DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian :=
  hin.core.toFacts

theorem DivisorRedInputs.stepDeletionFacts {hres : BlowupRestrictsToClosedSubscheme.{u}}
    (hin : DivisorRedInputs hres) (L : Principalization.{u}) (j : ℕ) :
    StepDeletionFacts hres L j :=
  stepDeletionFacts_of_isPullbackSeq hres L j
    (fun T hV hj Y q h _ hq E' hV' hcs hcs' B' hB' =>
      hin.trivial_of_coSupport_empty L j T hV hj Y q h hq E' hV' hcs hcs' B' hB')

theorem DivisorRedInputs.stepShape {hres : BlowupRestrictsToClosedSubscheme.{u}}
    (hin : DivisorRedInputs hres) (n : ℕ) (L O : Principalization.{u})
    (_hL : IsMaxOrderRedSpec (fun d => d < n) L O) :
    ∀ (j : ℕ) (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      (coSupport T.ideal T.mult).Nonempty → StepShape hres L j T hV hj := by
  intro j T hV hj _hdim hO hD hcs
  have : AlgebraicGeometry.IsNoetherian T.scheme := isNoetherian_scheme_of_valid T hV
  have h := step_structure hres hin.toFacts L j T hV hj hO hD hcs.ne_empty
  rcases h with ⟨hZ, hpr, hmk, hstep⟩ | ⟨hZ, hb, hpr, hmk, hstep⟩
  · exact Or.inl ⟨hZ, hpr, hmk, hstep hmk⟩
  · exact Or.inr ⟨hZ, hb, hpr, hmk, hstep hmk⟩

end DivisorRedStep

private theorem lowerStageStrictBaseChange_of_spec
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u}) (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ) :
    DivisorRedStep.LowerStageStrictBaseChange n L j := by
  constructor
  · intro T hV hdim hO hDB hj hcs Y q h _ _ hq E' hBE htake hV' hdim' hO' hDB' hjE hcs' hZ hZ'
    exact DivisorRedStep.isStrictPullbackSeq_lowerTop hres hfacts n L O hL j hbc T hV hdim hO hDB
      hj hcs Y q h hq E' hBE htake hV' hdim' hO' hDB' hjE hcs' hZ hZ'
  · intro T hV hdim hO hDB hj hcs Y q h _ _ hq E' hBE htake hV' hdim' hO' hDB' hjE hcs' hZ hZ'
    exact DivisorRedStep.isStrictPullbackSeq_lowerPre hres hfacts n L O hL j hbc T hV hdim hO hDB
      hj hcs Y q h hq E' hBE htake hV' hdim' hO' hDB' hjE hcs' hZ hZ'

theorem isDivisorRedSpec_divisorFamily_kollarRules
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hin : DivisorRedStep.DivisorRedInputs hres) :
    ∀ (n : ℕ) (L O : Principalization.{u}),
      IsMaxOrderRedSpec (fun d => d < n) L O →
      ∀ (j : ℕ),
        IsDivisorRedSpec (fun d => d ≤ n) j ((kollarRules hres).divisorFamily L j) L := by
  intro n L O hL j
  have hshapeN : ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      (coSupport T.ideal T.mult).Nonempty → DivisorRedStep.StepShape hres L j T hV hj :=
    fun T hV hj hdim hO hDB hcs => hin.stepShape n L O hL j T hV hj hdim hO hDB hcs
  have hshapeE : ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      coSupport T.ideal T.mult ≠ ∅ → DivisorRedStep.StepShape hres L j T hV hj :=
    fun T hV hj hdim hO hDB hcs =>
      hshapeN T hV hj hdim hO hDB (Set.nonempty_iff_ne_empty.mpr hcs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV hdim hO hDB hj K _ _ f E' hBE htake hV' hdim' hO' hDB' hjE
    have hjE2 : j < E'.length := hjE
    exact DivisorRedStep.divisorFamily_isPullbackSeq_field_spec hres hin.toFacts hin.baseChange
      hin.fieldFacts hin.fieldLower n L O hL j hshapeE T hV hdim hO hDB hj K f E' hBE htake
      hV' hdim' hO' hDB' hjE2
  · intro T hV hdim hO hDB hj K _ _ f E' hBE htake hV' hdim' hO' hDB' hjE
    have hjE2 : j < E'.length := hjE
    exact DivisorRedStep.divisorFamily_isStrictPullbackSeq_field_spec hres hin.toFacts
      hin.baseChange hin.fieldFacts hin.fieldLower n L O hL j hshapeE T hV hdim hO hDB hj K f E'
      hBE htake hV' hdim' hO' hDB' hjE2
  · intro T hV hdim hO hDB hj i hi x
    exact divisorFamily_kollarRules_orderAt_le hres hin.toFacts n L j T hV hdim hO hDB hj i hi x
  · intro T hV hdim hO hDB hj i hi
    exact divisorFamily_kollarRules_center_nonempty hres hin.toFacts n L O hL j T hV hdim hO hDB
      hj i hi
  · intro T hV hdim hO hDB hj hm J hVJ hdimJ him
    exact isPushforwardSeq_divisorFamily_kollarRules hres hin.toFacts n L O hL j T hV hdim hO
      (fun _ => hDB) hj hm J hVJ hdimJ him
  · intro T hV hdim hO hDB hj
    obtain ⟨D, b, h1, h2, h3, h4, h5, h6, h7⟩ :=
      divisorFamily_kollarRules_shape hres hin.toFacts hin.shapeFacts n L O hL j T hV hdim hO
        hDB hj
    refine ⟨D, b, h1, h2, h3, h4, ?_, h6, ?_⟩
    · intro t ht hb
      exact h5 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
    · intro t ht hb
      exact h7 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
  · intro T hV hdim hO hDB hj Y q h _ hq E' hBE htake hV' hdim' hO' hDB' hjE
    have hjE2 : j < E'.length := hjE
    exact DivisorRedStep.divisorFamily_isPullbackSeq hres hin.toFacts hin.baseChange
      hin.smoothImpliesFlat n L j (hin.stepDeletionFacts L j)
      (lowerStagePullbackBaseChange_of_isMaxOrderRedSpec hres hin.toFacts hin.baseChange
        hin.degenerateTransversal n L O hL j)
      hshapeN T hV hdim hO hDB hj Y q h hq E' hBE htake hV' hdim' hO' hDB' hjE2
  · intro T hV hdim hO hDB hj Y q h _ _ hq E' hBE htake hV' hdim' hO' hDB' hjE
    have hjE2 : j < E'.length := hjE
    exact DivisorRedStep.divisorFamily_isStrictPullbackSeq hres hin.toFacts hin.baseChange
      hin.smoothImpliesFlat n L j
      (lowerStageStrictBaseChange_of_spec hres hin.toFacts hin.baseChange n L O hL j)
      hshapeN T hV hdim hO hDB hj Y q h hq E' hBE htake hV' hdim' hO' hDB' hjE2
  · intro T hV hdim hO hDB hj hcs
    exact divisorFamily_kollarRules_length_eq_zero hres n L j T hV hdim hO hDB hj hcs

theorem isDivisorShiftSpec_divisorFamily_kollarRules
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hin : DivisorRedStep.DivisorRedInputs hres) :
    ∀ (n : ℕ) (L O : Principalization.{u}),
      IsMaxOrderRedSpec (fun d => d < n) L O →
      IsDivisorShiftSpec (fun d => d ≤ n) fun j => (kollarRules hres).divisorFamily L j :=
  fun n L O hL =>
    isDivisorShiftSpec_divisorFamily_of_stepShape hres hin.toFacts hin.baseChange hin.shiftFacts
      n L O hL (hin.stepShape n L O hL)

end Hironaka

end
