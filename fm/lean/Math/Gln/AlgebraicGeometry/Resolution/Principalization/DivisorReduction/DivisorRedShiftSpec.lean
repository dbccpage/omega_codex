import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRule
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShiftIndex
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.PrependCompare
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem isStrictPullbackSeq_divisorFamily_shift
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u}) (hsh : DivisorRedStep.ShiftFacts.{u})
    (n : ℕ) (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O)
    (hshape : ∀ (j : ℕ) (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      (coSupport T.ideal T.mult).Nonempty → DivisorRedStep.StepShape hres L j T hV hj)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hDB : T.DBalanced hV.locallyOfFiniteType) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBE : MarkedTriple.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).Valid) (hV₂ : (T.withBoundary L₂).Valid) :
    IsStrictPullbackSeq (𝟙 T.scheme)
      (((kollarRules hres).divisorFamily L j₂ (T.withBoundary L₂)).toBlowupSeq)
      (((kollarRules hres).divisorFamily L j₁ (T.withBoundary L₁)).toBlowupSeq) := by
  classical
  by_cases hcs : (coSupport T.ideal T.mult).Nonempty
  · have hN : AlgebraicGeometry.IsNoetherian T.scheme :=
      DivisorRedStep.isNoetherian_scheme_of_valid T hV
    have hN₁ : AlgebraicGeometry.IsNoetherian (T.withBoundary L₁).scheme :=
      DivisorRedStep.isNoetherian_scheme_of_valid _ hV₁
    have hN₂ : AlgebraicGeometry.IsNoetherian (T.withBoundary L₂).scheme :=
      DivisorRedStep.isNoetherian_scheme_of_valid _ hV₂
    have hflat : AlgebraicGeometry.Flat (𝟙 T.scheme) := inferInstance
    have hjb₁ : j₁ < (T.withBoundary L₁).boundary.length := hj₁
    have hjb₂ : j₂ < (T.withBoundary L₂).boundary.length := hj₂
    have hpre : DivisorRedStep.preIdeal (T.withBoundary L₁) j₁ hjb₁ =
        DivisorRedStep.preIdeal (T.withBoundary L₂) j₂ hjb₂ :=
      DivisorRedStep.preIdeal_withBoundary_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    have hs₁ : _ ∨ _ := hshape j₁ (T.withBoundary L₁) hV₁ hjb₁ hdim hO hDB hcs
    have hs₂ : _ ∨ _ := hshape j₂ (T.withBoundary L₂) hV₂ hjb₂ hdim hO hDB hcs
    simp only [divisorFamily_kollarRules_eq_step]
    rcases hs₁ with ⟨hZ₁, hpr₁, hmk₁, he₁⟩ | ⟨hZ₁, hb₁, hpr₁, hmk₁, he₁⟩
    · rcases hs₂ with ⟨hZ₂, hpr₂, hmk₂, he₂⟩ | ⟨hZ₂, hb₂, hpr₂, hmk₂, he₂⟩
      · have hstep : IsStrictPullbackSeq (𝟙 T.scheme)
            (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian (T.withBoundary L₂) j₂ hjb₂
              (DivisorRedStep.lowerIdealTop (T.withBoundary L₂))
              (DivisorRedStep.lowerBdryTop (T.withBoundary L₂))
              (L (DivisorRedStep.lowerTop (T.withBoundary L₂) j₂ hjb₂)) hpr₂).toSeq
            (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian (T.withBoundary L₁) j₁ hjb₁
              (DivisorRedStep.lowerIdealTop (T.withBoundary L₁))
              (DivisorRedStep.lowerBdryTop (T.withBoundary L₁))
              (L (DivisorRedStep.lowerTop (T.withBoundary L₁) j₁ hjb₁)) hpr₁).toSeq :=
          hfacts.isStrictPullbackSeq_ambientTower T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((DivisorRedStep.isPullback_lowerBaseChange hbc (T.withBoundary L₁) j₁ hjb₁
              (DivisorRedStep.lowerIdealTop (T.withBoundary L₁))
              (DivisorRedStep.lowerBdryTop (T.withBoundary L₁)) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ hpr₁ hpr₂
            (IsStrictPullbackSeq.ofMarkedSeq
              (A := DivisorRedStep.lowerTop (T.withBoundary L₂) j₂ hjb₂)
              (B := DivisorRedStep.lowerTop (T.withBoundary L₁) j₁ hjb₁) _ _ _
              (DivisorRedStep.isStrictPullbackSeq_shift_lowerTop hres hfacts n L O hL hbc hsh
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBE hV₁ hdim hO hDB hcs hV₂ hdim hO hDB hcs hZ₁))
        rw [he₁, he₂]
        simp only [BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]
        exact hstep
      · exact absurd (hpre.symm.trans hZ₁) hZ₂
    · rcases hs₂ with ⟨hZ₂, hpr₂, hmk₂, he₂⟩ | ⟨hZ₂, hb₂, hpr₂, hmk₂, he₂⟩
      · exact absurd (hpre.trans hZ₂) hZ₁
      · have hcomap : (DivisorRedStep.preIdeal (T.withBoundary L₁) j₁ hjb₁).comap
            (𝟙 (T.withBoundary L₁).scheme) =
            DivisorRedStep.preIdeal (T.withBoundary L₁) j₁ hjb₁ := by
          rw [Scheme.IdealSheafData.comap_id]
        have hZZ : DivisorRedStep.preIdeal (T.withBoundary L₂) j₂ hjb₂ =
            (DivisorRedStep.preIdeal (T.withBoundary L₁) j₁ hjb₁).comap
              (𝟙 (T.withBoundary L₁).scheme) := hpre.symm.trans hcomap.symm
        have hb₁' : IsBlowup (𝟙 (T.withBoundary L₁).scheme)
            ((DivisorRedStep.preIdeal (T.withBoundary L₁) j₁ hjb₁).comap
              (𝟙 (T.withBoundary L₁).scheme)) := by
          rw [hcomap]
          exact hb₁
        have hstep : IsStrictPullbackSeq (𝟙 T.scheme)
            (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian (T.withBoundary L₂) j₂ hjb₂
              (DivisorRedStep.lowerIdealPre (T.withBoundary L₂) j₂ hjb₂)
              (DivisorRedStep.lowerBdryPre (T.withBoundary L₂) j₂ hjb₂)
              (L (DivisorRedStep.lowerPre (T.withBoundary L₂) j₂ hjb₂)) hpr₂).toSeq
            (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian (T.withBoundary L₁) j₁ hjb₁
              (DivisorRedStep.lowerIdealPre (T.withBoundary L₁) j₁ hjb₁)
              (DivisorRedStep.lowerBdryPre (T.withBoundary L₁) j₁ hjb₁)
              (L (DivisorRedStep.lowerPre (T.withBoundary L₁) j₁ hjb₁)) hpr₁).toSeq :=
          hfacts.isStrictPullbackSeq_ambientTower T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((DivisorRedStep.isPullback_lowerBaseChange hbc (T.withBoundary L₁) j₁ hjb₁
              (DivisorRedStep.lowerIdealPre (T.withBoundary L₁) j₁ hjb₁)
              (DivisorRedStep.lowerBdryPre (T.withBoundary L₁) j₁ hjb₁) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ hpr₁ hpr₂
            (IsStrictPullbackSeq.ofMarkedSeq
              (A := DivisorRedStep.lowerPre (T.withBoundary L₂) j₂ hjb₂)
              (B := DivisorRedStep.lowerPre (T.withBoundary L₁) j₁ hjb₁) _ _ _
              (DivisorRedStep.isStrictPullbackSeq_shift_lowerPre hres hfacts n L O hL hbc hsh
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBE hV₁ hdim hO hDB hcs hV₂ hdim hO hDB hcs hZ₁))
        have hfin : IsStrictPullbackSeq (𝟙 T.scheme)
            (BlowupData.prepend (DivisorRedStep.preIdeal (T.withBoundary L₂) j₂ hjb₂) hb₂
              (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian (T.withBoundary L₂) j₂
                hjb₂ (DivisorRedStep.lowerIdealPre (T.withBoundary L₂) j₂ hjb₂)
                (DivisorRedStep.lowerBdryPre (T.withBoundary L₂) j₂ hjb₂)
                (L (DivisorRedStep.lowerPre (T.withBoundary L₂) j₂ hjb₂)) hpr₂)).toSeq
            (BlowupData.prepend (DivisorRedStep.preIdeal (T.withBoundary L₁) j₁ hjb₁) hb₁
              (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian (T.withBoundary L₁) j₁
                hjb₁ (DivisorRedStep.lowerIdealPre (T.withBoundary L₁) j₁ hjb₁)
                (DivisorRedStep.lowerBdryPre (T.withBoundary L₁) j₁ hjb₁)
                (L (DivisorRedStep.lowerPre (T.withBoundary L₁) j₁ hjb₁)) hpr₁)).toSeq := by
          rw [BlowupData.prepend_toSeq_congr hZZ hb₂ hb₁'
            (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian (T.withBoundary L₂) j₂ hjb₂
              (DivisorRedStep.lowerIdealPre (T.withBoundary L₂) j₂ hjb₂)
              (DivisorRedStep.lowerBdryPre (T.withBoundary L₂) j₂ hjb₂)
              (L (DivisorRedStep.lowerPre (T.withBoundary L₂) j₂ hjb₂)) hpr₂)]
          exact IsStrictPullbackSeq.prepend hstep _ hb₁ hb₁'
        rw [he₁, he₂]
        simp only [BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]
        exact hfin
  · have hcs0 : coSupport T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    exact IsStrictPullbackSeq.of_length_zero _ _ _
      (divisorFamily_kollarRules_length_eq_zero hres n L j₂ (T.withBoundary L₂) hV₂ hdim hO hDB
        hj₂ hcs0)
      (divisorFamily_kollarRules_length_eq_zero hres n L j₁ (T.withBoundary L₁) hV₁ hdim hO hDB
        hj₁ hcs0)

theorem strictShiftFacts_of_stepShape
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u}) (hsh : DivisorRedStep.ShiftFacts.{u})
    (n : ℕ) (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O)
    (hshape : ∀ (j : ℕ) (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      (coSupport T.ideal T.mult).Nonempty → DivisorRedStep.StepShape hres L j T hV hj) :
    DivisorRedStep.StrictShiftFacts hres n L :=
  ⟨fun T hV hdim hO hDB L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBE hV₁ hV₂ =>
    isStrictPullbackSeq_divisorFamily_shift hres hfacts hbc hsh n L O hL hshape T hV hdim hO hDB
      L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBE hV₁ hV₂⟩

theorem isDivisorShiftSpec_divisorFamily_of_stepShape
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u}) (hsh : DivisorRedStep.ShiftFacts.{u})
    (n : ℕ) (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O)
    (hshape : ∀ (j : ℕ) (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      (coSupport T.ideal T.mult).Nonempty → DivisorRedStep.StepShape hres L j T hV hj) :
    IsDivisorShiftSpec (fun d => d ≤ n) fun j => (kollarRules hres).divisorFamily L j :=
  DivisorRedStep.isDivisorShiftSpec_divisorFamily hres n L
    (strictShiftFacts_of_stepShape hres hfacts hbc hsh n L O hL hshape)

end Hironaka

end
