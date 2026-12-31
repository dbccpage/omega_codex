import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.PushforwardSupport
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCenterFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedEmptyCase
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldCoSupport
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldLower
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldLowerComparison
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldPreCompat
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldTopCompat
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedHardAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedInducedPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedNonSurjBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedPushCompat
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedPushedSmooth
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShape
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShapeInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShiftFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothFunctoriality
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepEasy
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepHard
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepLowerFunctoriality
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.FunctorialityInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.PushedKernel
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderCompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialOrderOffExceptional
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqDimBoundProof
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem kollarTwistFacts : ∀ (T : MarkedTriple.{u}), T.Valid →
    (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * DivisorRedStep.preIdeal T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, hJ⟩ := exists_mul_pow_preIdeal_eq_ideal T hV j hj
  refine ⟨J, ?_⟩
  rw [mul_comm]
  exact hJ

private theorem kollarOrderComap : OrderComapOffExceptional.{u} := by
  delta OrderComapOffExceptional
  exact fun T hT X' π Z hπ x' hx' A =>
    monomial_orderAt_comap_of_notMem_exceptional T hT Z X' π hπ x' hx' A

private theorem kollarBaseChangeFacts (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian) :
    DivisorRedStep.BaseChangeFacts.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comap_ne_top_of_surjective_hom
  · intro T hV Y q h inst hq m
    exact DivisorRedStep.coSupport_comap_of_smooth T hV Y q h hq m
  · exact DivisorRedStep.isPullback_inducedHom
  · exact DivisorRedStep.smooth_of_isPullback
  · exact DivisorRedStep.lowerIdealPre_comap_of_smooth kollarTwistFacts isBlowup_id_preIdeal
  · exact DivisorRedStep.lowerBdryPre_boundaryEquiv_of_smooth kollarTwistFacts
      isBlowup_id_preIdeal
  · exact DivisorRedStep.preIdeal_comap_of_smooth hfacts

private theorem kollarFieldFacts (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian) :
    DivisorRedFieldFacts.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact coSupport_withBoundary_baseChangeField T hV K f E' m
  · exact flat_baseChangeFieldProj
  · exact surjective_baseChangeFieldProj
  · exact withBoundary_preIdeal_baseChangeField hfacts MarkedTriple.validBoundaryReplacement

private theorem kollarFieldLowerFacts : DivisorRedStep.FieldLowerFacts.{u} := by
  refine ⟨comap_comap_idealSheafData, comap_baseChangeFieldProj_ne_top, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' hjE hD I₀ E₀ I₀' E₀' hI hE
    obtain ⟨E'', e, hs, hsu, h1, h2, h3, h4, h5, h6⟩ :=
      DivisorRedStep.lowerTriple_baseChange_comparison T j hj K f E' hjE hD I₀ E₀ I₀' E₀' hI hE
    exact ⟨E'', e, hs, hsu, h1.symm, h2, h3, h4, h5, h6⟩
  · intro T K inst1 inst2 f E'
    exact lowerIdealTop_withBoundary_baseChangeField T K f E'
  · intro T j hj K inst1 inst2 f E' hBE htake hjE
    exact DivisorRedStep.lowerBdryTop_baseChange_boundaryEquiv T j hj K f E' hBE htake hjE
  · intro T hV hO j hj K inst1 inst2 f E' hBE hjE htake hV' hpre
    exact DivisorRedStep.lowerIdealPre_baseChangeField kollarTwistFacts isBlowup_id_preIdeal T hV
      hO j hj K f E' hBE.symm hjE htake hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' hBE hjE htake hV' hpre
    exact DivisorRedStep.lowerBdryPre_baseChangeField kollarTwistFacts isBlowup_id_preIdeal T hV hO
      j hj K f E' hBE.symm hjE htake hV' hpre

private theorem kollarDegenerateFacts : DivisorRedStep.DegenerateTransversalFacts.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact DivisorRedStep.lowerIdealPre_comap_eq_lowerIdealTop_comap kollarTwistFacts
      isBlowup_id_preIdeal T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact DivisorRedStep.boundaryEquiv_lowerBdryPre_comap_lowerBdryTop_comap kollarTwistFacts
      isBlowup_id_preIdeal T hV j hj Y h htop

private theorem kollarShapeFacts (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact DivisorRedStep.isOpen_preimage_support_preIdeal T j hj
      (DivisorRedStep.preIdealBoundaryCompat_of_valid T hV j hj)
  · intro T inst j hj s hpr hmk
    exact DivisorRedStep.ker_pushedEmb_zero_top hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk
  · intro T inst j hj hb s hpr hmk
    exact DivisorRedStep.ker_pushedEmb_zero_pre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
      hmk
  · intro T hV j hj S
    exact DivisorRedStep.isSmoothDivisor_boundary_comap_isoZero T hV j hj S
  · intro T inst j hj s hpr hmk t ht
    exact DivisorRedStep.boundaryLocus_subset_top hres blowupOfNoetherianIsNoetherian T j hj s hpr
      hmk t ht
  · intro T inst j hj hb s hpr hmk t ht
    exact DivisorRedStep.boundaryLocus_subset_pre hres blowupOfNoetherianIsNoetherian T j hj hb s
      hpr hmk t ht
  · intro T hV
    exact DivisorRedStep.one_le_mult_of_valid T hV
  · intro T hV hOB hDB j hj hpre hlow inst s hpr hmk t ht
    exact DivisorRedStep.isSmoothDivisor_ker_pushedEmb_top hres blowupOfNoetherianIsNoetherian T hV
      hOB hDB j hj hpre hlow s hpr hmk t ht
  · intro T hV hOB hDB j hj hne hb hlow inst s hpr hmk t ht
    exact DivisorRedStep.isSmoothDivisor_ker_pushedEmb_pre hres blowupOfNoetherianIsNoetherian
      kollarOrderComap T hV hOB j hj hb hlow s hpr hmk
      (fun t _ => DivisorRedStep.pushedEmb_comp_proj_eq_proj_comp_subschemeι hres
        blowupOfNoetherianIsNoetherian T j hj (DivisorRedStep.lowerIdealPre T j hj)
        (DivisorRedStep.lowerBdryPre T j hj) s hpr t) t ht
  · intro T inst j hj s hpr hmk t
    exact DivisorRedStep.stageMap_eq_top hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk t
  · intro T inst j hj hb s hpr hmk t
    exact DivisorRedStep.stageMap_eq_pre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr hmk t
  · intro X Y f inst I
    exact support_ker_comp_subset_support_ker I.subschemeι f
  · intro T hV j hj
    exact DivisorRedStep.support_preIdeal_subset_support_boundary T j hj

private theorem kollarCoreFacts (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    DivisorRedStepCore hres blowupOfNoetherianIsNoetherian :=
  (divisorRedStepHard_of_laws hres blowupOfNoetherianIsNoetherian).toCore

theorem divisorRedInputs_kollarRules (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    DivisorRedStep.DivisorRedInputs hres := by
  have hcore := kollarCoreFacts hres
  have hfacts := hcore.toFacts
  refine
    { trivial_of_coSupport_empty := ?_
      baseChange := kollarBaseChangeFacts hres hfacts
      smoothImpliesFlat := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      degenerateTransversal := kollarDegenerateFacts
      fieldFacts := kollarFieldFacts hres hfacts
      shiftFacts := DivisorRedStep.shiftFacts
      fieldLower := kollarFieldLowerFacts
      core := hcore
      shapeFacts := kollarShapeFacts hres }
  intro L j T hV hj Y q h inst hq E' hV' hne hempty B' hB'
  exact DivisorRedEmpty.divisorFamily_trivial_of_coSupport_empty hres L j T hV hj Y q h hq E' hV'
    hne hempty B' hB'

theorem divisorRedStepFacts_kollarRules (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian :=
  (divisorRedInputs_kollarRules hres).toFacts

theorem isDivisorRedSpec_kollarDivisorFamily (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    ∀ (n : ℕ) (L O : Principalization.{u}),
      IsMaxOrderRedSpec (fun d => d < n) L O →
      ∀ (j : ℕ),
        IsDivisorRedSpec (fun d => d ≤ n) j ((kollarRules hres).divisorFamily L j) L :=
  isDivisorRedSpec_divisorFamily_kollarRules hres (divisorRedInputs_kollarRules hres)

theorem isDivisorShiftSpec_kollarDivisorFamily (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    ∀ (n : ℕ) (L O : Principalization.{u}),
      IsMaxOrderRedSpec (fun d => d < n) L O →
      IsDivisorShiftSpec (fun d => d ≤ n) fun j => (kollarRules hres).divisorFamily L j :=
  isDivisorShiftSpec_divisorFamily_kollarRules hres (divisorRedInputs_kollarRules hres)

end Hironaka
