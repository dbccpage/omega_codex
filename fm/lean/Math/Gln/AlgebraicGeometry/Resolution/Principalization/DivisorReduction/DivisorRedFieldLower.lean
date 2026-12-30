import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.PruneRel
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRule
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace DivisorRedStep

def StrictFieldBaseChangeBelow (n : ℕ) (L : Principalization.{u}) : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid → T.dim < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange K f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E' →
      ((T.baseChange K f).withBoundary E').Valid →
      ((T.baseChange K f).withBoundary E').dim < n →
      IsStrictPullbackSeq (baseChangeFieldProj T K f)
        (L ((T.baseChange K f).withBoundary E')).toBlowupSeq (L T).toBlowupSeq

def StrictSmoothPullbackBelow (n : ℕ) (L : Principalization.{u}) : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').Valid →
        ((T.pullbackAlong Y q h).withBoundary E').dim < n →
        IsStrictPullbackSeq h
          (L ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq (L T).toBlowupSeq

theorem strictFieldBaseChangeBelow_of_isMaxOrderRedSpec (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) : StrictFieldBaseChangeBelow n L :=
  hL.base_change_strict

theorem strictSmoothPullbackBelow_of_isMaxOrderRedSpec (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) : StrictSmoothPullbackBelow n L :=
  hL.smooth_pullback_strict

private theorem seq_heq_of_eq (L : Principalization.{u}) {A B : MarkedTriple.{u}} (h : A = B) :
    HEq (L A).toBlowupSeq (L B).toBlowupSeq := by
  cases h; rfl

structure FieldLowerFacts : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  comap_baseChangeFieldProj_ne_top :
    ∀ (T : MarkedTriple.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (baseChangeFieldProj T K f) ≠ ⊤
  lowerTriple_baseChange_comparison :
    ∀ (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData)
      (hjE : j < E'.length)
      (hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (baseChangeFieldProj T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.baseChange K f).scheme.IdealSheafData)
      (E₀' : List (T.baseChange K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (baseChangeFieldProj T K f))
      (_hE : MarkedTriple.BoundaryEquiv
        (List.take (E'.length - 1) (E₀'.eraseIdx j))
        (List.map (fun D => D.comap (baseChangeFieldProj T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((lowerTriple T j hj I₀ E₀).baseChange K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, hjE⟩).subscheme ⟶ ((lowerTriple T j hj I₀ E₀).baseChange K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        MarkedTriple.BoundaryEquiv ((lowerTriple T j hj I₀ E₀).baseChange K f).boundary E'' ∧
        e ≫ baseChangeFieldProj (lowerTriple T j hj I₀ E₀) K f =
          lowerBaseChange T j hj I₀ E₀ (T.baseChange K f).scheme (baseChangeFieldProj T K f)
            (E'.get ⟨j, hjE⟩) hD ∧
        e ≫ (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').structMap =
          (E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap ∧
        MarkedTriple.BoundaryEquiv
          (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
            (List.take (E'.length - 1) (E₀'.eraseIdx j)))
          (List.map (fun D => D.comap e) E'') ∧
        (((T.baseChange K f).subst (E'.get ⟨j, hjE⟩).subscheme
              ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
              (I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
                (List.take (E'.length - 1) (E₀'.eraseIdx j)))).Valid →
          (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').Valid) ∧
        (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').dim =
          ((T.baseChange K f).subst (E'.get ⟨j, hjE⟩).subscheme
              ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
              (I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
                (List.take (E'.length - 1) (E₀'.eraseIdx j)))).dim
  lowerIdealTop_baseChange :
    ∀ (T : MarkedTriple.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange K f).scheme.IdealSheafData),
      lowerIdealTop ((T.baseChange K f).withBoundary E') =
        (lowerIdealTop T).comap (baseChangeFieldProj T K f)
  lowerBdryTop_baseChange :
    ∀ (T : MarkedTriple.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary →
      j < E'.length →
      MarkedTriple.BoundaryEquiv
        (List.take (E'.length - 1)
          ((lowerBdryTop ((T.baseChange K f).withBoundary E')).eraseIdx j))
        (List.map (fun D => D.comap (baseChangeFieldProj T K f))
          (List.take (T.boundary.length - 1) ((lowerBdryTop T).eraseIdx j)))
  lowerIdealPre_baseChange :
    ∀ (T : MarkedTriple.{u}), T.Valid → T.OrderBounded →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E' →
        ∀ (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary →
          ((T.baseChange K f).withBoundary E').Valid →
          preIdeal ((T.baseChange K f).withBoundary E') j hjE =
            (preIdeal T j hj).comap (baseChangeFieldProj T K f) →
          lowerIdealPre ((T.baseChange K f).withBoundary E') j hjE =
            (lowerIdealPre T j hj).comap (baseChangeFieldProj T K f)
  lowerBdryPre_baseChange :
    ∀ (T : MarkedTriple.{u}), T.Valid → T.OrderBounded →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E' →
        ∀ (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary →
          ((T.baseChange K f).withBoundary E').Valid →
          preIdeal ((T.baseChange K f).withBoundary E') j hjE =
            (preIdeal T j hj).comap (baseChangeFieldProj T K f) →
          MarkedTriple.BoundaryEquiv
            (List.take (E'.length - 1)
              ((lowerBdryPre ((T.baseChange K f).withBoundary E') j hjE).eraseIdx j))
            (List.map (fun D => D.comap (baseChangeFieldProj T K f))
              (List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j)))

private theorem lower_strict_aux (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hflf : FieldLowerFacts.{u}) (n : ℕ) (L : Principalization.{u})
    (hfe : StrictFieldBaseChangeBelow n L) (hsm : StrictSmoothPullbackBelow n L) (j : ℕ)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n)
    (hj : j < T.boundary.length) (hcs : (coSupport T.ideal T.mult).Nonempty)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hV' : ((T.baseChange K f).withBoundary E').Valid)
    (hdim' : ((T.baseChange K f).withBoundary E').dim ≤ n)
    (hjE : j < E'.length)
    (hcs' : (coSupport ((T.baseChange K f).withBoundary E').ideal T.mult).Nonempty)
    (hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (baseChangeFieldProj T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.baseChange K f).scheme.IdealSheafData)
    (E₀' : List (T.baseChange K f).scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (baseChangeFieldProj T K f))
    (hE : MarkedTriple.BoundaryEquiv (List.take (E'.length - 1) (E₀'.eraseIdx j))
      (List.map (fun D => D.comap (baseChangeFieldProj T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (hvT : (lowerTriple T j hj I₀ E₀).Valid)
    (hvS : (lowerTriple ((T.baseChange K f).withBoundary E') j hjE I₀' E₀').Valid) :
    IsStrictPullbackSeq
      (lowerBaseChange T j hj I₀ E₀ (T.baseChange K f).scheme (baseChangeFieldProj T K f)
        (E'.get ⟨j, hjE⟩) hD)
      (L (lowerTriple ((T.baseChange K f).withBoundary E') j hjE I₀' E₀')).toBlowupSeq
      (L (lowerTriple T j hj I₀ E₀)).toBlowupSeq := by
  obtain ⟨E'', e, hsme, hsue, ha, hb, hc, hdbe, heV, hfd⟩ :=
    hflf.lowerTriple_baseChange_comparison T j hj K f E' hjE hD I₀ E₀ I₀' E₀' hI hE
  have hMV : (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').Valid := heV hvS
  have hMd : (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').dim < n := by
    rw [hfd]
    exact lt_of_lt_of_le
      (hfacts.lowerTriple_dim_lt ((T.baseChange K f).withBoundary E') hV' hcs' j hjE I₀' E₀')
      hdim'
  have hdimT : (lowerTriple T j hj I₀ E₀).dim < n :=
    lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj I₀ E₀) hdim
  have h1 := hfe (lowerTriple T j hj I₀ E₀) hvT hdimT K f E'' ha hMV hMd
  have hsq : lowerBaseChange T j hj I₀ E₀ (T.baseChange K f).scheme (baseChangeFieldProj T K f)
        (E'.get ⟨j, hjE⟩) hD ≫ (T.boundary.get ⟨j, hj⟩).subschemeι
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ baseChangeFieldProj T K f :=
    inducedHom_comp (baseChangeFieldProj T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD
  have hid : (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').ideal.comap e
      = I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι := by
    have k1 := hflf.comap_comap _ _ _ e
      (baseChangeFieldProj (lowerTriple T j hj I₀ E₀) K f)
      (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    have k2 := congrArg
      (fun (φ : (E'.get ⟨j, hjE⟩).subscheme ⟶ (lowerTriple T j hj I₀ E₀).scheme) =>
        (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap φ) hb
    have k3 := hflf.comap_comap _ _ _
      (lowerBaseChange T j hj I₀ E₀ (T.baseChange K f).scheme (baseChangeFieldProj T K f)
        (E'.get ⟨j, hjE⟩) hD)
      (T.boundary.get ⟨j, hj⟩).subschemeι I₀
    have k4 := congrArg
      (fun (φ : (E'.get ⟨j, hjE⟩).subscheme ⟶ T.scheme) => I₀.comap φ) hsq
    have k5 := hflf.comap_comap _ _ _ (E'.get ⟨j, hjE⟩).subschemeι
      (baseChangeFieldProj T K f) I₀
    have k6 := congrArg
      (fun (I : (T.baseChange K f).scheme.IdealSheafData) =>
        I.comap (E'.get ⟨j, hjE⟩).subschemeι) hI
    exact k1.trans (k2.trans (k3.trans (k4.trans (k5.symm.trans k6.symm))))
  have htriple : ((((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j)))
      = lowerTriple ((T.baseChange K f).withBoundary E') j hjE I₀' E₀' :=
    congrArg (fun I => (T.baseChange K f).subst (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) I
        (List.map (fun (D : (T.baseChange K f).scheme.IdealSheafData) =>
            D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j)))) hid
  have hbe : MarkedTriple.BoundaryEquiv
      ((((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) e).boundary
      (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
        (List.take (E'.length - 1) (E₀'.eraseIdx j))) := hdbe.symm
  have hva : (((((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j)))).Valid := by
    rw [htriple]; exact hvS
  have hdd : (((((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j)))).dim < n := by
    rw [htriple]
    exact lt_of_lt_of_le
      (hfacts.lowerTriple_dim_lt ((T.baseChange K f).withBoundary E') hV' hcs' j hjE I₀' E₀')
      hdim'
  have h2 := @hsm (((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'') hMV hMd
      (E'.get ⟨j, hjE⟩).subscheme
      ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) e hsme hsue hc
      (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
        (List.take (E'.length - 1) (E₀'.eraseIdx j))) hbe hva hdd
  have h4 : IsStrictPullbackSeq
      (lowerBaseChange T j hj I₀ E₀ (T.baseChange K f).scheme (baseChangeFieldProj T K f)
        (E'.get ⟨j, hjE⟩) hD)
      (L (((((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').pullbackAlong
          (E'.get ⟨j, hjE⟩).subscheme
          ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) e).withBoundary
          (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
            (List.take (E'.length - 1) (E₀'.eraseIdx j))))).toBlowupSeq
      (L (lowerTriple T j hj I₀ E₀)).toBlowupSeq := by
    rw [← hb]
    exact h2.comp h1
  have hLe : (L (((((lowerTriple T j hj I₀ E₀).baseChange K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j))))).toBlowupSeq
      = (L (lowerTriple ((T.baseChange K f).withBoundary E') j hjE I₀' E₀')).toBlowupSeq :=
    eq_of_heq (seq_heq_of_eq L htriple)
  exact (congrArg (fun t : BlowupSeq (E'.get ⟨j, hjE⟩).subscheme =>
      IsStrictPullbackSeq
        (lowerBaseChange T j hj I₀ E₀ (T.baseChange K f).scheme (baseChangeFieldProj T K f)
          (E'.get ⟨j, hjE⟩) hD) t (L (lowerTriple T j hj I₀ E₀)).toBlowupSeq) hLe).mp h4

theorem lowerStageFieldBaseChange_of_strict (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hflf : FieldLowerFacts.{u}) (n : ℕ) (L : Principalization.{u})
    (hfe : StrictFieldBaseChangeBelow n L) (hsm : StrictSmoothPullbackBelow n L) (j : ℕ) :
    LowerStageFieldBaseChange n L j := by
  constructor
  · intro T hV hdim hO hDB hj hcs K instK instC f E' hBE htake hV' hdim' hO' hDB' hjE hcs'
      hZ hZ'
    exact lower_strict_aux hres hfacts hflf n L hfe hsm j T hV hdim hj hcs K f E' hV' hdim'
      hjE hcs' (get_eq_comap_baseChangeField T j hj K f E' hjE htake)
      (lowerIdealTop T) (lowerBdryTop T)
      (lowerIdealTop ((T.baseChange K f).withBoundary E'))
      (lowerBdryTop ((T.baseChange K f).withBoundary E'))
      (hflf.lowerIdealTop_baseChange T K f E')
      (hflf.lowerBdryTop_baseChange T j hj K f E' hBE htake hjE)
      (hfacts.valid_lowerTop T hV hO hDB j hj hZ)
      (hfacts.valid_lowerTop ((T.baseChange K f).withBoundary E') hV' hO' hDB' j hjE hZ')
  · intro T hV hdim hO hDB hj hcs K instK instC f E' hBE htake hV' hdim' hO' hDB' hjE hcs'
      hZ hZ'
    have hZ2 : preIdeal ((T.baseChange K f).withBoundary E') j hjE ≠ ⊤ := by
      rw [hZ']
      exact hflf.comap_baseChangeFieldProj_ne_top T K f (preIdeal T j hj) hZ
    exact lower_strict_aux hres hfacts hflf n L hfe hsm j T hV hdim hj hcs K f E' hV' hdim'
      hjE hcs' (get_eq_comap_baseChangeField T j hj K f E' hjE htake)
      (lowerIdealPre T j hj) (lowerBdryPre T j hj)
      (lowerIdealPre ((T.baseChange K f).withBoundary E') j hjE)
      (lowerBdryPre ((T.baseChange K f).withBoundary E') j hjE)
      (hflf.lowerIdealPre_baseChange T hV hO j hj K f E' hBE hjE htake hV' hZ')
      (hflf.lowerBdryPre_baseChange T hV hO j hj K f E' hBE hjE htake hV' hZ')
      (hfacts.valid_lowerPre T hV hO hDB j hj hZ)
      (hfacts.valid_lowerPre ((T.baseChange K f).withBoundary E') hV' hO' hDB' j hjE hZ2)

theorem divisorFamily_isStrictPullbackSeq_field_spec
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u}) (hfbc : DivisorRedFieldFacts.{u})
    (hflf : FieldLowerFacts.{u}) (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ)
    (hshape : ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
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
      (((kollarRules hres).divisorFamily L j T).toBlowupSeq) :=
  divisorFamily_isStrictPullbackSeq_field hres hfacts hbc hfbc n L j
    (lowerStageFieldBaseChange_of_strict hres hfacts hflf n L
      (strictFieldBaseChangeBelow_of_isMaxOrderRedSpec n L O hL)
      (strictSmoothPullbackBelow_of_isMaxOrderRedSpec n L O hL) j)
    hshape T hV hdim hO hDB hj K f E' hBE htake hV' hdim' hO' hDB' hjE

theorem divisorFamily_isPullbackSeq_field_spec
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u}) (hfbc : DivisorRedFieldFacts.{u})
    (hflf : FieldLowerFacts.{u}) (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ)
    (hshape : ∀ (T : MarkedTriple.{u}) (hV : T.Valid) (hj : j < T.boundary.length),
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
    IsPullbackSeq (baseChangeFieldProj T K f)
      (((kollarRules hres).divisorFamily L j ((T.baseChange K f).withBoundary E')).toBlowupSeq)
      (((kollarRules hres).divisorFamily L j T).toBlowupSeq) :=
  divisorFamily_isPullbackSeq_field hres hfacts hbc hfbc n L j
    (lowerStageFieldBaseChange_of_strict hres hfacts hflf n L
      (strictFieldBaseChangeBelow_of_isMaxOrderRedSpec n L O hL)
      (strictSmoothPullbackBelow_of_isMaxOrderRedSpec n L O hL) j)
    hshape
    (fun S hS hdS hOS hDS hjS i hi =>
      divisorFamily_kollarRules_center_nonempty hres hfacts n L O hL j S hS hdS hOS hDS hjS i hi)
    (fun _Y s hs => BlowupSeq.prune_equiv_self s hs)
    T hV hdim hO hDB hj K f E' hBE htake hV' hdim' hO' hDB' hjE

end DivisorRedStep

end Hironaka
