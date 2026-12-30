import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRule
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

private theorem ofSeq_toSeq_strict {X X' : Scheme.{u}} (φ : X' ⟶ X) (B' : BlowupSeq X')
    (B : BlowupSeq X) (h : IsStrictPullbackSeq φ B' B) :
    IsStrictPullbackSeq φ (BlowupData.ofSeq B').toSeq (BlowupData.ofSeq B).toSeq := by
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hlA : (BlowupData.ofSeq B').toSeq.length = B'.length := by
    rw [BlowupData.toSeq_length, BlowupData.ofSeq_length]
  have hlB : (BlowupData.ofSeq B).toSeq.length = B.length := by
    rw [BlowupData.toSeq_length, BlowupData.ofSeq_length]
  refine ⟨by rw [hlA, hlB, hlen], fun i hi => σ i (hi.trans_eq hlA), ?_, ?_, ?_⟩
  · simp only [BlowupData.toSeq_isoZero, BlowupData.ofSeq_isoZero]
    exact h0
  · intro i hi
    simp only [BlowupData.toSeq_blowupMap, BlowupData.ofSeq_map]
    exact hpb i (hi.trans_eq hlA)
  · intro i hi
    simp only [BlowupData.toSeq_center, BlowupData.ofSeq_center]
    exact hc i (hi.trans_eq hlA)

theorem IsStrictPullbackSeq.ofMarkedSeq {A B : MarkedTriple.{u}} (φ : A.scheme ⟶ B.scheme)
    (sA : A.Seq) (sB : B.Seq)
    (h : IsStrictPullbackSeq φ sA.toBlowupSeq sB.toBlowupSeq) :
    IsStrictPullbackSeq φ (MarkedBlowupData.ofMarkedSeq sA).toBlowupData.toSeq
      (MarkedBlowupData.ofMarkedSeq sB).toBlowupData.toSeq := by
  rw [MarkedBlowupData.ofMarkedSeq_toBlowupData sA,
    MarkedBlowupData.ofMarkedSeq_toBlowupData sB]
  exact ofSeq_toSeq_strict φ _ _ h

theorem BlowupData.prepend_toSeq_congr {X : Scheme.{u}} {Z Z' : X.IdealSheafData} (hZZ : Z = Z')
    (hZ : IsBlowup (𝟙 X) Z) (hZ' : IsBlowup (𝟙 X) Z') (d : BlowupData X) :
    (BlowupData.prepend Z hZ d).toSeq = (BlowupData.prepend Z' hZ' d).toSeq := by
  subst hZZ
  rfl

structure SmoothImpliesFlat : Prop where
  flat_of_smooth : ∀ (X Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.Smooth f →
    AlgebraicGeometry.Flat f

namespace DivisorRedStep

structure LowerStageStrictBaseChange (n : ℕ) (L : Principalization.{u}) (j : ℕ) : Prop where
  isStrictPullbackSeq_lowerTop :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
      (_hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (coSupport T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
      (_hBE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid)
      (_hdim' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
      (_hO' : ((T.pullbackAlong Y q h).withBoundary E').OrderBounded)
      (_hDB' : ((T.pullbackAlong Y q h).withBoundary E').DBalanced hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (_hcs' : (coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (_hZ : preIdeal T j hj = ⊤)
      (_hZ' : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = ⊤),
      IsStrictPullbackSeq
        (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩)
          (get_eq_comap T j hj Y q h E' hjE htake))
        (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toBlowupSeq
        (L (lowerTop T j hj)).toBlowupSeq
  isStrictPullbackSeq_lowerPre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
      (_hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (coSupport T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
      (_hBE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid)
      (_hdim' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
      (_hO' : ((T.pullbackAlong Y q h).withBoundary E').OrderBounded)
      (_hDB' : ((T.pullbackAlong Y q h).withBoundary E').DBalanced hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (_hcs' : (coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (_hZ : preIdeal T j hj ≠ ⊤)
      (_hZ' : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
        (preIdeal T j hj).comap h),
      IsStrictPullbackSeq
        (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h (E'.get ⟨j, hjE⟩)
          (get_eq_comap T j hj Y q h E' hjE htake))
        (L (lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toBlowupSeq
        (L (lowerPre T j hj)).toBlowupSeq

def StepShape (hres : BlowupRestrictsToClosedSubscheme.{u}) (L : Principalization.{u}) (j : ℕ)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length) : Prop :=
  letI : AlgebraicGeometry.IsNoetherian T.scheme := isNoetherian_scheme_of_valid T hV
  (preIdeal T j hj = ⊤ ∧
      ∃ (hpr : (MarkedBlowupData.ofMarkedSeq (L (lowerTop T j hj))).ProperCenters)
        (hmk : (pushed hres blowupOfNoetherianIsNoetherian T j hj (lowerIdealTop T)
            (lowerBdryTop T) (L (lowerTop T j hj)) hpr).IsMarked
            T.structMap T.ideal T.mult T.boundary),
        step hres blowupOfNoetherianIsNoetherian T (fun S _ => L S) j =
          ((pushed hres blowupOfNoetherianIsNoetherian T j hj (lowerIdealTop T)
              (lowerBdryTop T) (L (lowerTop T j hj)) hpr).toMarkedData
              T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq) ∨
    (preIdeal T j hj ≠ ⊤ ∧
      ∃ (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
        (hpr : (MarkedBlowupData.ofMarkedSeq (L (lowerPre T j hj))).ProperCenters)
        (hmk : (BlowupData.prepend (preIdeal T j hj) hb
            (pushed hres blowupOfNoetherianIsNoetherian T j hj (lowerIdealPre T j hj)
              (lowerBdryPre T j hj) (L (lowerPre T j hj)) hpr)).IsMarked
            T.structMap T.ideal T.mult T.boundary),
        step hres blowupOfNoetherianIsNoetherian T (fun S _ => L S) j =
          ((BlowupData.prepend (preIdeal T j hj) hb
              (pushed hres blowupOfNoetherianIsNoetherian T j hj (lowerIdealPre T j hj)
                (lowerBdryPre T j hj) (L (lowerPre T j hj)) hpr)).toMarkedData
              T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq)

theorem divisorFamily_isStrictPullbackSeq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : BaseChangeFacts.{u}) (hsf : SmoothImpliesFlat.{u}) (n : ℕ) (L : Principalization.{u})
    (j : ℕ) (hlow : LowerStageStrictBaseChange n L j)
    (hshape : ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      (coSupport T.ideal T.mult).Nonempty → StepShape hres L j T hV hj)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid)
    (hdim' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hO' : ((T.pullbackAlong Y q h).withBoundary E').OrderBounded)
    (hDB' : ((T.pullbackAlong Y q h).withBoundary E').DBalanced hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsStrictPullbackSeq h
      (((kollarRules hres).divisorFamily L j
        ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq)
      (((kollarRules hres).divisorFamily L j T).toBlowupSeq) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := isNoetherian_scheme_of_valid T hV
  have : AlgebraicGeometry.IsNoetherian
      ((T.pullbackAlong Y q h).withBoundary E').scheme :=
    isNoetherian_scheme_of_valid _ hV'
  have : AlgebraicGeometry.IsNoetherian Y := isNoetherian_scheme_of_valid _ hV'
  have : AlgebraicGeometry.Flat h := hsf.flat_of_smooth T.scheme Y h inferInstance
  rw [divisorFamily_kollarRules_eq_step hres L j ((T.pullbackAlong Y q h).withBoundary E'),
    divisorFamily_kollarRules_eq_step hres L j T]
  by_cases hcs : coSupport T.ideal T.mult = ∅
  · have hcs2 : coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [coSupport_withBoundary hbc T hV Y q h hq E' T.mult, hcs] at hx
      exact hx
    rw [step_eq_empty_of_coSupport_empty hres blowupOfNoetherianIsNoetherian
        ((T.pullbackAlong Y q h).withBoundary E') (fun S _ => L S) j hjE hcs2,
      step_eq_empty_of_coSupport_empty hres blowupOfNoetherianIsNoetherian T
        (fun S _ => L S) j hj hcs]
    exact IsStrictPullbackSeq.of_length_zero h _ _ rfl rfl
  · have hcsne : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have hcsne' : (coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty := by
      obtain ⟨x, hx⟩ := hcsne
      obtain ⟨y, rfl⟩ := h.surjective x
      refine ⟨y, ?_⟩
      rw [coSupport_withBoundary hbc T hV Y q h hq E' T.mult]
      exact hx
    have hpre : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE
        = (preIdeal T j hj).comap h :=
      hbc.preIdeal_comap T hV Y q h hq E' hBE j hj hjE htake hV'
    have hsT := hshape T hV hj hdim hO hDB hcsne
    have hsT' := hshape ((T.pullbackAlong Y q h).withBoundary E') hV' hjE hdim' hO' hDB' hcsne'
    unfold StepShape at hsT hsT'
    rcases hsT with ⟨hZ, hpr, _hmk, hstep⟩ | ⟨hZ, hb, hpr, _hmk, hstep⟩
    · rcases hsT' with ⟨hZ', hpr', _hmk', hstep'⟩ | ⟨hZ', _hb', _hpr', _hmk', _hstep'⟩
      · rw [hstep, hstep', BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
          BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]
        exact hfacts.isStrictPullbackSeq_ambientTower _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
          (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩)
            (get_eq_comap T j hj Y q h E' hjE htake))
          ((isPullback_lowerBaseChange hbc T j hj (lowerIdealTop T) (lowerBdryTop T) Y h
            (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake)).flip)
          (MarkedBlowupData.ofMarkedSeq (L (lowerTop T j hj))).toBlowupData
          (MarkedBlowupData.ofMarkedSeq
            (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupData
          hpr hpr'
          (IsStrictPullbackSeq.ofMarkedSeq _ _ _
            (hlow.isStrictPullbackSeq_lowerTop T hV hdim hO hDB hj hcsne Y q h hq E' hBE htake
              hV' hdim' hO' hDB' hjE hcsne' hZ hZ'))
      · exfalso
        have htc : (preIdeal T j hj).comap h = ⊤ := by
          rw [hZ]
          simp
        exact hZ' (hpre.trans htc)
    · rcases hsT' with ⟨hZ', _hpr', _hmk', _hstep'⟩ | ⟨_hZ', hb', hpr', _hmk', hstep'⟩
      · have hcontra : (preIdeal T j hj).comap h = ⊤ := by rw [← hpre]; exact hZ'
        exact absurd hcontra (comap_ne_top_of_surjective hbc h (preIdeal T j hj) hZ)
      · rw [hstep, hstep', BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
          BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]
        have hb'' : IsBlowup (𝟙 Y) ((preIdeal T j hj).comap h) :=
          isBlowup_id_comap_preIdeal hres hfacts j T Y q h E' hV' hj hjE hpre
        have hamb := hfacts.isStrictPullbackSeq_ambientTower _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
          (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
            (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake))
          ((isPullback_lowerBaseChange hbc T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
            (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake)).flip)
          (MarkedBlowupData.ofMarkedSeq (L (lowerPre T j hj))).toBlowupData
          (MarkedBlowupData.ofMarkedSeq
            (L (lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupData
          hpr hpr'
          (IsStrictPullbackSeq.ofMarkedSeq _ _ _
            (hlow.isStrictPullbackSeq_lowerPre T hV hdim hO hDB hj hcsne Y q h hq E' hBE htake
              hV' hdim' hO' hDB' hjE hcsne' hZ hpre))
        have key := hamb.prepend (preIdeal T j hj) hb hb''
        rw [BlowupData.prepend_toSeq_congr hpre hb' hb''
          (pushed hres blowupOfNoetherianIsNoetherian
            ((T.pullbackAlong Y q h).withBoundary E') j hjE
            (lowerIdealPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)
            (lowerBdryPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)
            (L (lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)) hpr')]
        exact key

end DivisorRedStep

end Hironaka

end
