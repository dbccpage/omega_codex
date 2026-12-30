import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRule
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

namespace DivisorRedStep

structure DegenerateTransversalFacts : Prop where
  lowerIdealPre_comap_eq_lowerIdealTop_comap :
    ∀ (T : MarkedTriple.{u}) (_hV : T.Valid) (_hO : T.OrderBounded) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (preIdeal T j hj).comap h = ⊤ →
      (lowerIdealPre T j hj).comap h = (lowerIdealTop T).comap h
  boundaryEquiv_lowerBdryPre_comap_lowerBdryTop_comap :
    ∀ (T : MarkedTriple.{u}) (_hV : T.Valid) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (preIdeal T j hj).comap h = ⊤ →
      MarkedTriple.BoundaryEquiv
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((lowerBdryTop T).eraseIdx j)))

structure StepDeletionFacts (hres : BlowupRestrictsToClosedSubscheme.{u})
    (L : Principalization.{u}) (j : ℕ) : Prop where
  isPullbackSeq_of_coSupport_empty :
    ∀ (T : MarkedTriple.{u}) (_hV : T.Valid) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullbackAlong Y q h).withBoundary E').Valid →
        (coSupport T.ideal T.mult).Nonempty →
        coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
        ∀ (B' : BlowupSeq Y), B'.length = 0 →
          IsPullbackSeq h B' (((kollarRules hres).divisorFamily L j T).toBlowupSeq)
  isPullbackSeq_of_length_eq_zero :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : BlowupSeq X') (B : BlowupSeq X),
      B'.length = 0 → B.length = 0 → IsPullbackSeq φ B' B
  isPullbackSeq_ofMarkedSeq :
    ∀ (A B : MarkedTriple.{u}) (φ : A.scheme ⟶ B.scheme) (sA : A.Seq) (sB : B.Seq),
      IsPullbackSeq φ sA.toBlowupSeq sB.toBlowupSeq →
      IsPullbackSeq φ (MarkedBlowupData.ofMarkedSeq sA).toBlowupData.toSeq
        (MarkedBlowupData.ofMarkedSeq sB).toBlowupData.toSeq

structure LowerStagePullbackBaseChange (n : ℕ) (L : Principalization.{u}) (j : ℕ) : Prop where
  isPullbackSeq_lowerMixed :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
      (_hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (coSupport T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (_hZc : (preIdeal T j hj).comap h = ⊤)
      (_hZ' : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = ⊤),
      IsPullbackSeq
        (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
          (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake))
        (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toBlowupSeq
        (L (lowerPre T j hj)).toBlowupSeq
  isPullbackSeq_lowerTop :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
      (_hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (coSupport T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      IsPullbackSeq
        (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩)
          (get_eq_comap T j hj Y q h E' hjE htake))
        (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toBlowupSeq
        (L (lowerTop T j hj)).toBlowupSeq
  isPullbackSeq_lowerPre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (_hdim : T.dim ≤ n) (_hO : T.OrderBounded)
      (_hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (coSupport T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (_hZc : (preIdeal T j hj).comap h ≠ ⊤)
      (_hZ' : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
        (preIdeal T j hj).comap h),
      IsPullbackSeq
        (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
          (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake))
        (L (lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toBlowupSeq
        (L (lowerPre T j hj)).toBlowupSeq

theorem divisorFamily_isPullbackSeq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : BaseChangeFacts.{u}) (hsf : SmoothImpliesFlat.{u}) (n : ℕ) (L : Principalization.{u})
    (j : ℕ) (hdel : StepDeletionFacts hres L j)
    (hlow : LowerStagePullbackBaseChange n L j)
    (hshape : ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBounded → T.DBalanced hV.locallyOfFiniteType →
      (coSupport T.ideal T.mult).Nonempty → StepShape hres L j T hV hj)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n) (hO : T.OrderBounded)
    (hDB : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid)
    (hdim' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hO' : ((T.pullbackAlong Y q h).withBoundary E').OrderBounded)
    (hDB' : ((T.pullbackAlong Y q h).withBoundary E').DBalanced hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsPullbackSeq h
      (((kollarRules hres).divisorFamily L j
        ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq)
      (((kollarRules hres).divisorFamily L j T).toBlowupSeq) := by
  classical
  have hmult : ((T.pullbackAlong Y q h).withBoundary E').mult = T.mult := rfl
  by_cases hcs : (coSupport T.ideal T.mult).Nonempty
  · by_cases hcs' : (coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty
    · have hZeq : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE
          = (preIdeal T j hj).comap h :=
        hbc.preIdeal_comap T hV Y q h hq E' hBE j hj hjE htake hV'
      have _hNT : AlgebraicGeometry.IsNoetherian T.scheme := isNoetherian_scheme_of_valid T hV
      have _hNY : AlgebraicGeometry.IsNoetherian Y :=
        isNoetherian_scheme_of_valid ((T.pullbackAlong Y q h).withBoundary E') hV'
      have _hfl : AlgebraicGeometry.Flat h := hsf.flat_of_smooth T.scheme Y h inferInstance
      rw [divisorFamily_kollarRules_eq_step hres L j T,
        divisorFamily_kollarRules_eq_step hres L j ((T.pullbackAlong Y q h).withBoundary E')]
      rcases hshape T hV hj hdim hO hDB hcs with ⟨hZ, hpr, hmk, heq⟩ | ⟨hZ, hb, hpr, hmk, heq⟩
      · rcases hshape ((T.pullbackAlong Y q h).withBoundary E') hV' hjE hdim' hO' hDB' hcs' with
          ⟨hZ', hpr', hmk', heq'⟩ | ⟨hZ', hb', hpr', hmk', heq'⟩
        · rw [heq, heq', BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
            BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩)
              (get_eq_comap T j hj Y q h E' hjE htake))
            ((isPullback_lowerBaseChange hbc T j hj (lowerIdealTop T) (lowerBdryTop T) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupData.ofMarkedSeq (L (lowerTop T j hj))).toBlowupData
            (MarkedBlowupData.ofMarkedSeq
              (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE) (lowerTop T j hj)
              (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩)
                (get_eq_comap T j hj Y q h E' hjE htake))
              (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (lowerTop T j hj))
              (hlow.isPullbackSeq_lowerTop T hV hdim hO hDB hj hcs Y q h hq E' hBE htake hV'
                hdim' hO' hDB' hjE hcs' hZ hZ'))
        · refine absurd ?_ hZ'
          rw [hZeq, hZ]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases hshape ((T.pullbackAlong Y q h).withBoundary E') hV' hjE hdim' hO' hDB' hcs' with
          ⟨hZ', hpr', hmk', heq'⟩ | ⟨hZ', hb', hpr', hmk', heq'⟩
        · have htop : (preIdeal T j hj).comap h = ⊤ := hZeq.symm.trans hZ'
          rw [heq, heq', BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
            BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]
          refine IsPullbackSeq.prependSkip ?_ (preIdeal T j hj) hb htop
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake))
            ((isPullback_lowerBaseChange hbc T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)
              Y h (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupData.ofMarkedSeq (L (lowerPre T j hj))).toBlowupData
            (MarkedBlowupData.ofMarkedSeq
              (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE) (lowerPre T j hj)
              (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
                (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake))
              (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (lowerPre T j hj))
              (hlow.isPullbackSeq_lowerMixed T hV hdim hO hDB hj hcs Y q h hq E' hBE htake hV'
                hdim' hO' hDB' hjE hcs' hZ htop hZ'))
        · have hne : (preIdeal T j hj).comap h ≠ ⊤ := fun hcc => hZ' (hZeq.trans hcc)
          have hbb : IsBlowup (𝟙 Y) ((preIdeal T j hj).comap h) :=
            isBlowup_id_comap_preIdeal hres hfacts j T Y q h E' hV' hj hjE hZeq
          rw [heq, heq', BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
            BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
            BlowupData.prepend_toSeq_congr hZeq hb' hbb]
          refine IsPullbackSeq.prepend ?_ (preIdeal T j hj) hb hbb hne
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake))
            ((isPullback_lowerBaseChange hbc T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)
              Y h (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupData.ofMarkedSeq (L (lowerPre T j hj))).toBlowupData
            (MarkedBlowupData.ofMarkedSeq
              (L (lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE) (lowerPre T j hj)
              (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
                (E'.get ⟨j, hjE⟩) (get_eq_comap T j hj Y q h E' hjE htake))
              (L (lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (lowerPre T j hj))
              (hlow.isPullbackSeq_lowerPre T hV hdim hO hDB hj hcs Y q h hq E' hBE htake hV'
                hdim' hO' hDB' hjE hcs' hZ hne hZeq))
    · have hempty : coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((kollarRules hres).divisorFamily L j
          ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq).length = 0 := by
        refine divisorFamily_kollarRules_length_eq_zero hres n L j _ hV' hdim' hO' hDB' hjE ?_
        rw [hmult]
        exact hempty
      exact hdel.isPullbackSeq_of_coSupport_empty T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : coSupport T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have hempty' : coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ := by
      rw [coSupport_withBoundary hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((kollarRules hres).divisorFamily L j T).toBlowupSeq).length = 0 :=
      divisorFamily_kollarRules_length_eq_zero hres n L j T hV hdim hO hDB hj hempty
    have hlen' : (((kollarRules hres).divisorFamily L j
        ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq).length = 0 := by
      refine divisorFamily_kollarRules_length_eq_zero hres n L j _ hV' hdim' hO' hDB' hjE ?_
      rw [hmult]
      exact hempty'
    exact hdel.isPullbackSeq_of_length_eq_zero T.scheme Y h _ _ hlen' hlen

end DivisorRedStep

end Hironaka

end
