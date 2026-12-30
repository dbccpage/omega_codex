import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.PruneBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackSeqEquiv
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRule
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

noncomputable abbrev baseChangeFieldProj (T : MarkedTriple.{u}) (K : Type u) [Field K]
    (f : T.base →+* K) :=
  CategoryTheory.Limits.pullback.fst T.structMap (Hironaka.specMapField T.base K f)

theorem get_eq_comap_baseChangeField (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData) (hjE : j < E'.length)
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary) :
    E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (baseChangeFieldProj T K f) := by
  have hj' : j < (T.baseChange K f).boundary.length := by
    have h := congrArg List.length htake
    simp only [List.length_take] at h
    omega
  have h1 : E'.get ⟨j, hjE⟩ = (T.baseChange K f).boundary.get ⟨j, hj'⟩ :=
    get_eq_get_of_take_succ_eq E' (T.baseChange K f).boundary j htake hjE hj'
  have key : ∀ (hh :
      j < (List.map (fun D => D.comap (baseChangeFieldProj T K f)) T.boundary).length),
      (List.map (fun D => D.comap (baseChangeFieldProj T K f)) T.boundary)[j]'hh
        = (T.boundary[j]'hj).comap (baseChangeFieldProj T K f) := by
    intro hh
    simp
  exact h1.trans (key hj')

structure DivisorRedFieldFacts : Prop where
  coSupport_baseChange :
    ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (K : Type u) [Field K] (f : T.base →+* K)
      (E' : List (T.baseChange K f).scheme.IdealSheafData) (m : ℕ),
      coSupport ((T.baseChange K f).withBoundary E').ideal m =
        (baseChangeFieldProj T K f) ⁻¹' coSupport T.ideal m
  flat_proj :
    ∀ (T : MarkedTriple.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (baseChangeFieldProj T K f)
  surjective_proj :
    ∀ (T : MarkedTriple.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (baseChangeFieldProj T K f)
  withBoundary_preIdeal :
    ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange K f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E' →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
        List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary →
        ((T.baseChange K f).withBoundary E').Valid →
        DivisorRedStep.preIdeal ((T.baseChange K f).withBoundary E') j hjE =
          (DivisorRedStep.preIdeal T j hj).comap (baseChangeFieldProj T K f)

structure LowerStageFieldBaseChange (n : ℕ) (L : Principalization.{u}) (j : ℕ) : Prop where
  isStrictPullbackSeq_lowerTop :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
      (_hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (coSupport T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData)
      (_hBE : MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary)
      (hV' : ((T.baseChange K f).withBoundary E').Valid)
      (_hdim' : ((T.baseChange K f).withBoundary E').dim ≤ n)
      (_hO' : ((T.baseChange K f).withBoundary E').OrderBounded)
      (_hDB' : ((T.baseChange K f).withBoundary E').DBalanced hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (_hcs' : (coSupport ((T.baseChange K f).withBoundary E').ideal T.mult).Nonempty)
      (_hZ : DivisorRedStep.preIdeal T j hj = ⊤)
      (_hZ' : DivisorRedStep.preIdeal ((T.baseChange K f).withBoundary E') j hjE = ⊤),
      IsStrictPullbackSeq
        (DivisorRedStep.lowerBaseChange T j hj (DivisorRedStep.lowerIdealTop T)
          (DivisorRedStep.lowerBdryTop T) (T.baseChange K f).scheme (baseChangeFieldProj T K f)
          (E'.get ⟨j, hjE⟩) (get_eq_comap_baseChangeField T j hj K f E' hjE htake))
        (L (DivisorRedStep.lowerTop ((T.baseChange K f).withBoundary E') j hjE)).toBlowupSeq
        (L (DivisorRedStep.lowerTop T j hj)).toBlowupSeq
  isStrictPullbackSeq_lowerPre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
      (_hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (coSupport T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData)
      (_hBE : MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary)
      (hV' : ((T.baseChange K f).withBoundary E').Valid)
      (_hdim' : ((T.baseChange K f).withBoundary E').dim ≤ n)
      (_hO' : ((T.baseChange K f).withBoundary E').OrderBounded)
      (_hDB' : ((T.baseChange K f).withBoundary E').DBalanced hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (_hcs' : (coSupport ((T.baseChange K f).withBoundary E').ideal T.mult).Nonempty)
      (_hZ : DivisorRedStep.preIdeal T j hj ≠ ⊤)
      (_hZ' : DivisorRedStep.preIdeal ((T.baseChange K f).withBoundary E') j hjE =
        (DivisorRedStep.preIdeal T j hj).comap (baseChangeFieldProj T K f)),
      IsStrictPullbackSeq
        (DivisorRedStep.lowerBaseChange T j hj (DivisorRedStep.lowerIdealPre T j hj)
          (DivisorRedStep.lowerBdryPre T j hj) (T.baseChange K f).scheme
          (baseChangeFieldProj T K f) (E'.get ⟨j, hjE⟩)
          (get_eq_comap_baseChangeField T j hj K f E' hjE htake))
        (L (DivisorRedStep.lowerPre ((T.baseChange K f).withBoundary E') j hjE)).toBlowupSeq
        (L (DivisorRedStep.lowerPre T j hj)).toBlowupSeq

theorem divisorFamily_isStrictPullbackSeq_field (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u}) (hfbc : DivisorRedFieldFacts.{u}) (n : ℕ)
    (L : Principalization.{u}) (j : ℕ) (hlow : LowerStageFieldBaseChange n L j)
    (_hshape : ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      coSupport T.ideal T.mult ≠ ∅ → DivisorRedStep.StepShape hres L j T hV hj)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary)
    (hV' : ((T.baseChange K f).withBoundary E').Valid)
    (hdim' : ((T.baseChange K f).withBoundary E').dim ≤ n)
    (hO' : ((T.baseChange K f).withBoundary E').OrderBounded)
    (hDB' : ((T.baseChange K f).withBoundary E').DBalanced hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsStrictPullbackSeq (baseChangeFieldProj T K f)
      (((kollarRules hres).divisorFamily L j ((T.baseChange K f).withBoundary E')).toBlowupSeq)
      (((kollarRules hres).divisorFamily L j T).toBlowupSeq) := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    DivisorRedStep.isNoetherian_scheme_of_valid T hV
  have hNTb : AlgebraicGeometry.IsNoetherian ((T.baseChange K f).withBoundary E').scheme :=
    DivisorRedStep.isNoetherian_scheme_of_valid _ hV'
  have : AlgebraicGeometry.IsNoetherian (T.baseChange K f).scheme := hNTb
  have : AlgebraicGeometry.IsNoetherian
      (CategoryTheory.Limits.pullback T.structMap (specMapField T.base K f)) := hNTb
  have : AlgebraicGeometry.Flat (baseChangeFieldProj T K f) := hfbc.flat_proj T K f
  have : AlgebraicGeometry.Flat
      (show (T.baseChange K f).scheme ⟶ T.scheme from baseChangeFieldProj T K f) :=
    hfbc.flat_proj T K f
  have : AlgebraicGeometry.Flat
      (show ((T.baseChange K f).withBoundary E').scheme ⟶ T.scheme from
        baseChangeFieldProj T K f) := hfbc.flat_proj T K f
  have hsurj0 : AlgebraicGeometry.Surjective (baseChangeFieldProj T K f) :=
    hfbc.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show (T.baseChange K f).scheme ⟶ T.scheme from baseChangeFieldProj T K f) :=
    hfbc.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show ((T.baseChange K f).withBoundary E').scheme ⟶ T.scheme from
        baseChangeFieldProj T K f) := hfbc.surjective_proj T K f
  have hmult : ((T.baseChange K f).withBoundary E').mult = T.mult := by
    rw [MarkedTriple.withBoundary_mult, MarkedTriple.baseChange_mult]
  have hcsEq : coSupport ((T.baseChange K f).withBoundary E').ideal T.mult =
      (baseChangeFieldProj T K f) ⁻¹' coSupport T.ideal T.mult :=
    hfbc.coSupport_baseChange T hV K f E' T.mult
  by_cases hcs : coSupport T.ideal T.mult = ∅
  · have hcs'' : coSupport ((T.baseChange K f).withBoundary E').ideal
        ((T.baseChange K f).withBoundary E').mult = ∅ := by
      rw [hmult, hcsEq, hcs]
      exact Set.preimage_empty
    exact IsStrictPullbackSeq.of_length_zero _ _ _
      (divisorFamily_kollarRules_length_eq_zero hres n L j _ hV' hdim' hO' hDB' hjE hcs'')
      (divisorFamily_kollarRules_length_eq_zero hres n L j T hV hdim hO hDB hj hcs)
  · have hcsne : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hcs
    have hcsne' : (coSupport ((T.baseChange K f).withBoundary E').ideal T.mult).Nonempty := by
      rw [hcsEq]
      exact hcsne.preimage hsurj0.surj
    have hcs' : coSupport ((T.baseChange K f).withBoundary E').ideal
        ((T.baseChange K f).withBoundary E').mult ≠ ∅ := by
      rw [hmult]
      exact Set.nonempty_iff_ne_empty.1 hcsne'
    have hpre : DivisorRedStep.preIdeal ((T.baseChange K f).withBoundary E') j hjE =
        (DivisorRedStep.preIdeal T j hj).comap (baseChangeFieldProj T K f) :=
      hfbc.withBoundary_preIdeal T hV K f E' hBE j hj hjE htake hV'
    rw [divisorFamily_kollarRules_eq_step hres L j ((T.baseChange K f).withBoundary E'),
      divisorFamily_kollarRules_eq_step hres L j T]
    rcases DivisorRedStep.step_structure hres hfacts L j T hV hj hO hDB hcs with
      ⟨hZ, hpr, hmk0, heq⟩ | ⟨hZ, hb, hpr, hmk0, heq⟩
    · have hZ' : DivisorRedStep.preIdeal ((T.baseChange K f).withBoundary E') j hjE = ⊤ := by
        rw [hpre, hZ]
        simp
        rfl
      rcases DivisorRedStep.step_structure hres hfacts L j ((T.baseChange K f).withBoundary E')
          hV' hjE hO' hDB' hcs' with ⟨-, hpr2, hmk2, heq2⟩ | ⟨hZ2, -⟩
      · have hlower := hlow.isStrictPullbackSeq_lowerTop T hV hdim hO hDB hj hcsne K f E' hBE
          htake hV' hdim' hO' hDB' hjE hcsne' hZ hZ'
        have hlower2 := IsStrictPullbackSeq.ofMarkedSeq
          (DivisorRedStep.lowerBaseChange T j hj (DivisorRedStep.lowerIdealTop T)
            (DivisorRedStep.lowerBdryTop T) (T.baseChange K f).scheme
            (baseChangeFieldProj T K f) (E'.get ⟨j, hjE⟩)
            (get_eq_comap_baseChangeField T j hj K f E' hjE htake))
          (L (DivisorRedStep.lowerTop ((T.baseChange K f).withBoundary E') j hjE))
          (L (DivisorRedStep.lowerTop T j hj)) hlower
        rw [heq hmk0, heq2 hmk2, BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
          BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]
        exact hfacts.isStrictPullbackSeq_ambientTower T.scheme (T.baseChange K f).scheme
          (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι
          (baseChangeFieldProj T K f)
          (DivisorRedStep.lowerBaseChange T j hj (DivisorRedStep.lowerIdealTop T)
            (DivisorRedStep.lowerBdryTop T) (T.baseChange K f).scheme
            (baseChangeFieldProj T K f) (E'.get ⟨j, hjE⟩)
            (get_eq_comap_baseChangeField T j hj K f E' hjE htake))
          ((DivisorRedStep.isPullback_lowerBaseChange hbc T j hj (DivisorRedStep.lowerIdealTop T)
            (DivisorRedStep.lowerBdryTop T) (T.baseChange K f).scheme
            (baseChangeFieldProj T K f) (E'.get ⟨j, hjE⟩)
            (get_eq_comap_baseChangeField T j hj K f E' hjE htake)).flip)
          (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerTop T j hj))).toBlowupData
          (MarkedBlowupData.ofMarkedSeq
            (L (DivisorRedStep.lowerTop ((T.baseChange K f).withBoundary E') j hjE))).toBlowupData
          hpr hpr2 hlower2
      · exact absurd hZ' hZ2
    · have hZ' : DivisorRedStep.preIdeal ((T.baseChange K f).withBoundary E') j hjE ≠ ⊤ := by
        rw [hpre]
        exact DivisorRedStep.comap_ne_top_of_surjective hbc (baseChangeFieldProj T K f)
          (DivisorRedStep.preIdeal T j hj) hZ
      rcases DivisorRedStep.step_structure hres hfacts L j ((T.baseChange K f).withBoundary E')
          hV' hjE hO' hDB' hcs' with ⟨hZ2, -⟩ | ⟨-, hb2, hpr2, hmk2, heq2⟩
      · exact absurd hZ2 hZ'
      · have hlower := hlow.isStrictPullbackSeq_lowerPre T hV hdim hO hDB hj hcsne K f E' hBE
          htake hV' hdim' hO' hDB' hjE hcsne' hZ hpre
        have hlower2 := IsStrictPullbackSeq.ofMarkedSeq
          (DivisorRedStep.lowerBaseChange T j hj (DivisorRedStep.lowerIdealPre T j hj)
            (DivisorRedStep.lowerBdryPre T j hj) (T.baseChange K f).scheme
            (baseChangeFieldProj T K f) (E'.get ⟨j, hjE⟩)
            (get_eq_comap_baseChangeField T j hj K f E' hjE htake))
          (L (DivisorRedStep.lowerPre ((T.baseChange K f).withBoundary E') j hjE))
          (L (DivisorRedStep.lowerPre T j hj)) hlower
        have key : IsStrictPullbackSeq (baseChangeFieldProj T K f)
            (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian
              ((T.baseChange K f).withBoundary E') j hjE
              (DivisorRedStep.lowerIdealPre ((T.baseChange K f).withBoundary E') j hjE)
              (DivisorRedStep.lowerBdryPre ((T.baseChange K f).withBoundary E') j hjE)
              (L (DivisorRedStep.lowerPre ((T.baseChange K f).withBoundary E') j hjE))
              hpr2).toSeq
            (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
              (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
              (L (DivisorRedStep.lowerPre T j hj)) hpr).toSeq :=
          hfacts.isStrictPullbackSeq_ambientTower T.scheme (T.baseChange K f).scheme
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι
            (baseChangeFieldProj T K f)
            (DivisorRedStep.lowerBaseChange T j hj (DivisorRedStep.lowerIdealPre T j hj)
              (DivisorRedStep.lowerBdryPre T j hj) (T.baseChange K f).scheme
              (baseChangeFieldProj T K f) (E'.get ⟨j, hjE⟩)
              (get_eq_comap_baseChangeField T j hj K f E' hjE htake))
            ((DivisorRedStep.isPullback_lowerBaseChange hbc T j hj
              (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)
              (T.baseChange K f).scheme (baseChangeFieldProj T K f) (E'.get ⟨j, hjE⟩)
              (get_eq_comap_baseChangeField T j hj K f E' hjE htake)).flip)
            (MarkedBlowupData.ofMarkedSeq (L (DivisorRedStep.lowerPre T j hj))).toBlowupData
            (MarkedBlowupData.ofMarkedSeq
              (L (DivisorRedStep.lowerPre ((T.baseChange K f).withBoundary E') j
                hjE))).toBlowupData
            hpr hpr2 hlower2
        have hb2' : IsBlowup (𝟙 ((T.baseChange K f).withBoundary E').scheme)
            (DivisorRedStep.preIdeal ((T.baseChange K f).withBoundary E') j hjE) := hb2
        rw [hpre] at hb2'
        rw [heq hmk0, heq2 hmk2, BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
          BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
          BlowupData.prepend_toSeq_congr hpre hb2 hb2'
            (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian
              ((T.baseChange K f).withBoundary E') j hjE
              (DivisorRedStep.lowerIdealPre ((T.baseChange K f).withBoundary E') j hjE)
              (DivisorRedStep.lowerBdryPre ((T.baseChange K f).withBoundary E') j hjE)
              (L (DivisorRedStep.lowerPre ((T.baseChange K f).withBoundary E') j hjE)) hpr2)]
        exact key.prepend (DivisorRedStep.preIdeal T j hj) hb hb2'

theorem divisorFamily_isPullbackSeq_field (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u}) (hfbc : DivisorRedFieldFacts.{u}) (n : ℕ)
    (L : Principalization.{u}) (j : ℕ) (hlow : LowerStageFieldBaseChange n L j)
    (hshape : ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      coSupport T.ideal T.mult ≠ ∅ → DivisorRedStep.StepShape hres L j T hV hj)
    (hcenters : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.dim ≤ n → T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length →
      ∀ i, i < ((kollarRules hres).divisorFamily L j T).length →
        ((((kollarRules hres).divisorFamily L j T).center i).support.carrier).Nonempty)
    (hprune : ∀ (Y : Scheme.{u}) (s : BlowupSeq Y),
      (∀ i, i < s.length → s.center i ≠ ⊤) → s.prune.Equiv s)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary)
    (hV' : ((T.baseChange K f).withBoundary E').Valid)
    (hdim' : ((T.baseChange K f).withBoundary E').dim ≤ n)
    (hO' : ((T.baseChange K f).withBoundary E').OrderBounded)
    (hDB' : ((T.baseChange K f).withBoundary E').DBalanced hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsPullbackSeq (baseChangeFieldProj T K f)
      (((kollarRules hres).divisorFamily L j ((T.baseChange K f).withBoundary E')).toBlowupSeq)
      (((kollarRules hres).divisorFamily L j T).toBlowupSeq) := by
  have hstrict := divisorFamily_isStrictPullbackSeq_field hres hfacts hbc hfbc n L j hlow hshape
    T hV hdim hO hDB hj K f E' hBE htake hV' hdim' hO' hDB' hjE
  refine hstrict.prune_isPullbackSeq.of_equiv ?_
  refine hprune _ _ ?_
  intro i hi
  exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
    (hcenters ((T.baseChange K f).withBoundary E') hV' hdim' hO' hDB' hjE i hi)

end Hironaka
