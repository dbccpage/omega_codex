import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.ConstantCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def markedTripleOf (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : MarkedTriple.{u} :=
  MarkedTriple.mk k X p I 1 E

@[simp] theorem markedTripleOf_base (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (markedTripleOf k X p I E).base = k := rfl

@[simp] theorem markedTripleOf_scheme (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (markedTripleOf k X p I E).scheme = X := rfl

@[simp] theorem markedTripleOf_structMap (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (markedTripleOf k X p I E).structMap = p := rfl

@[simp] theorem markedTripleOf_ideal (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (markedTripleOf k X p I E).ideal = I := rfl

@[simp] theorem markedTripleOf_mult (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (markedTripleOf k X p I E).mult = 1 := rfl

@[simp] theorem markedTripleOf_boundary (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (markedTripleOf k X p I E).boundary = E := rfl

@[simp] theorem markedTripleOf_dim (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (markedTripleOf k X p I E).dim = schemeDim X := rfl

theorem markedTripleOf_pullbackAlong (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) :
    (markedTripleOf k X p I E).pullbackAlong Y q h
      = markedTripleOf k Y q (I.comap h) (E.map fun D => D.comap h) := rfl

theorem markedTripleOf_valid (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E) :
    (markedTripleOf k X p I E).Valid where
  charZero := inferInstanceAs (CharZero k)
  locallyOfFiniteType := inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p)
  nonzeroOnComponents := hI
  one_le_mult := le_refl 1
  quasiCompact := inferInstanceAs (AlgebraicGeometry.QuasiCompact p)
  smooth := inferInstanceAs (AlgebraicGeometry.Smooth p)
  snc := hE

def RadicalCenterProp : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (J : X.IdealSheafData),
    (↑Z.support : Set ↥X) ⊆ (↑J.support : Set ↥X) → J ≤ Z

namespace AlgorithmRules

def bodySeq (B : AlgorithmRules.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : MarkedBlowupSeq p I 1 E :=
  (B.stageOut (schemeDim X)).maxOrderRed (markedTripleOf k X p I E)

theorem bodySeq_eq (B : AlgorithmRules.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    B.bodySeq k X p I E
      = (B.stageOut (schemeDim X)).maxOrderRed (markedTripleOf k X p I E) := rfl

end AlgorithmRules

def PrincipalizationDef1 (B : AlgorithmRules.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (j : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion j],
    j ≫ p' = p →
    ∀ (c : ℕ), 1 ≤ c → HasConstantCodim p' j c →
    ∀ (I : X.IdealSheafData), NonzeroOnComponents I →
      NonzeroOnComponents (imageIdeal j I) →
      CoordinatesDef2 p ([] : List X.IdealSheafData) →
      CoordinatesDef2 p' ([] : List X'.IdealSheafData) →
      IsPushforwardSeq j (B.bodySeq k X p I []).toBlowupSeq
        (B.bodySeq k X' p' (imageIdeal j I) []).toBlowupSeq

namespace AlgorithmRules

private theorem bodySeq_stage (B : AlgorithmRules.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) {N : ℕ} (h : schemeDim X ≤ N) :
    (B.bodySeq k X p I E).toBlowupSeq
      = ((B.stageOut N).maxOrderRed (markedTripleOf k X p I E)).toBlowupSeq := by
  have hs : (B.stageOut (schemeDim X)).maxOrderRed (markedTripleOf k X p I E)
      = (B.stageOut N).maxOrderRed (markedTripleOf k X p I E) :=
    (B.stageOut_maxOrderRed_stable h (markedTripleOf k X p I E)
      (le_of_eq (markedTripleOf_dim k X p I E))).symm
  exact congrArg (fun s : (markedTripleOf k X p I E).Seq => s.toBlowupSeq) hs

theorem radicalCenters_bodySeq (B : AlgorithmRules.{u}) (hrad : RadicalCenterProp.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (_hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (_hE : CoordinatesDef2 p E) :
    RadicalCenters (B.bodySeq k X p I E) := by
  intro i hi J hJ
  have hsm : AlgebraicGeometry.Smooth
      (((B.bodySeq k X p I E).center i).subschemeι ≫ (B.bodySeq k X p I E).stageMap i) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact (B.bodySeq k X p I E).center_smooth i hi
  exact hrad k ((B.bodySeq k X p I E).obj i) ((B.bodySeq k X p I E).stageMap i)
    ((B.bodySeq k X p I E).center i) J hJ

def principalizationAt (B : AlgorithmRules.{u}) (hrad : RadicalCenterProp.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E) : MarkedSeq p I E :=
  (B.bodySeq k X p I E).toMarkedSeq (B.radicalCenters_bodySeq hrad k X p I hI E hE)

def principalization (B : AlgorithmRules.{u}) (hrad : RadicalCenterProp.{u}) :
    PrincAlg.{u} :=
  fun k ik icz X p ism ift iqc I hI E hE =>
    @principalizationAt B hrad k ik icz X p ism ift iqc I hI E hE

theorem principalization_toBlowupSeq (B : AlgorithmRules.{u}) (hrad : RadicalCenterProp.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E) :
    (B.principalization hrad k X p I hI E hE).toBlowupSeq
      = (B.bodySeq k X p I E).toBlowupSeq :=
  MarkedBlowupSeq.toMarkedSeq_toBlowupSeq (B.bodySeq k X p I E)
    (B.radicalCenters_bodySeq hrad k X p I hI E hE)

theorem principalization_finalIdeal (B : AlgorithmRules.{u}) (hrad : RadicalCenterProp.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E) :
    (B.principalization hrad k X p I hI E hE).finalIdeal
      = (B.bodySeq k X p I E).finalIdeal :=
  MarkedBlowupSeq.toMarkedSeq_finalIdeal (B.bodySeq k X p I E)
    (B.radicalCenters_bodySeq hrad k X p I hI E hE)

private theorem bodySeq_smoothPullback (B : AlgorithmRules.{u}) (hB : B.Correct)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (hφ : φ ≫ p = p')
    (hI' : NonzeroOnComponents (I.comap φ))
    (hE' : CoordinatesDef2 p' (E.map fun D => D.comap φ)) :
    IsPullbackSeq φ
      (B.bodySeq k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toBlowupSeq
      (B.bodySeq k X p I E).toBlowupSeq := by
  have hV := markedTripleOf_valid k X p I hI E hE
  have hV' := markedTripleOf_valid k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hE'
  have hPX : (markedTripleOf k X p I E).dim ≤ max (schemeDim X) (schemeDim X') :=
    le_max_left _ _
  have hPY : (markedTripleOf k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (schemeDim X) (schemeDim X') := le_max_right _ _
  rw [B.bodySeq_stage k X p I E (le_max_left (schemeDim X) (schemeDim X')),
    B.bodySeq_stage k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (schemeDim X) (schemeDim X'))]
  exact @IsMaxOrderRedSpec.pullback_of_smooth
    (fun d => d ≤ max (schemeDim X) (schemeDim X'))
    ((B.stageOut (max (schemeDim X) (schemeDim X'))).maxOrderRed)
    ((B.stageOut (max (schemeDim X) (schemeDim X'))).orderRed)
    (B.stageOut_maxOrderRed_spec hB (max (schemeDim X) (schemeDim X')))
    (markedTripleOf k X p I E) hV hPX X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ)) hφ hV' hPY

private theorem bodySeq_smoothPullback_strict (B : AlgorithmRules.{u}) (hB : B.Correct)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
    (hφ : φ ≫ p = p')
    (hI' : NonzeroOnComponents (I.comap φ))
    (hE' : CoordinatesDef2 p' (E.map fun D => D.comap φ)) :
    IsStrictPullbackSeq φ
      (B.bodySeq k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toBlowupSeq
      (B.bodySeq k X p I E).toBlowupSeq := by
  have hV := markedTripleOf_valid k X p I hI E hE
  have hV' := markedTripleOf_valid k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hE'
  have hPX : (markedTripleOf k X p I E).dim ≤ max (schemeDim X) (schemeDim X') :=
    le_max_left _ _
  have hPY : (markedTripleOf k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (schemeDim X) (schemeDim X') := le_max_right _ _
  rw [B.bodySeq_stage k X p I E (le_max_left (schemeDim X) (schemeDim X')),
    B.bodySeq_stage k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (schemeDim X) (schemeDim X'))]
  exact @IsMaxOrderRedSpec.strictPullback_of_smooth
    (fun d => d ≤ max (schemeDim X) (schemeDim X'))
    ((B.stageOut (max (schemeDim X) (schemeDim X'))).maxOrderRed)
    ((B.stageOut (max (schemeDim X) (schemeDim X'))).orderRed)
    (B.stageOut_maxOrderRed_spec hB (max (schemeDim X) (schemeDim X')))
    (markedTripleOf k X p I E) hV hPX X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ))
    (inferInstanceAs (AlgebraicGeometry.Surjective φ)) hφ hV' hPY

private theorem bodySeq_baseChange (B : AlgorithmRules.{u}) (hB : B.Correct)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))]
    (hI' : NonzeroOnComponents
      (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))))
    (hE' : CoordinatesDef2 (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))) :
    IsPullbackSeq (CategoryTheory.Limits.pullback.fst p (specMapField k K f))
      (B.bodySeq K (CategoryTheory.Limits.pullback p (specMapField k K f))
        (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))).toBlowupSeq
      (B.bodySeq k X p I E).toBlowupSeq := by
  have hV := markedTripleOf_valid k X p I hI E hE
  have hV' := markedTripleOf_valid K (CategoryTheory.Limits.pullback p (specMapField k K f))
    (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))) hE'
  have hPX : (markedTripleOf k X p I E).dim
      ≤ max (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f))) :=
    le_max_left _ _
  have hPY : (markedTripleOf K (CategoryTheory.Limits.pullback p (specMapField k K f))
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))).dim
      ≤ max (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f))) :=
    le_max_right _ _
  rw [B.bodySeq_stage k X p I E
      (le_max_left (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f)))),
    B.bodySeq_stage K (CategoryTheory.Limits.pullback p (specMapField k K f))
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))
      (le_max_right (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f))))]
  exact (B.stageOut_maxOrderRed_spec hB
      (max (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f))))).pullback_of_baseChange
    (markedTripleOf k X p I E) hV hPX K f hV' hPY

private theorem bodySeq_baseChange_strict (B : AlgorithmRules.{u}) (hB : B.Correct)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))]
    (hI' : NonzeroOnComponents
      (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))))
    (hE' : CoordinatesDef2 (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))) :
    IsStrictPullbackSeq (CategoryTheory.Limits.pullback.fst p (specMapField k K f))
      (B.bodySeq K (CategoryTheory.Limits.pullback p (specMapField k K f))
        (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))).toBlowupSeq
      (B.bodySeq k X p I E).toBlowupSeq := by
  have hV := markedTripleOf_valid k X p I hI E hE
  have hV' := markedTripleOf_valid K (CategoryTheory.Limits.pullback p (specMapField k K f))
    (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))) hE'
  have hPX : (markedTripleOf k X p I E).dim
      ≤ max (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f))) :=
    le_max_left _ _
  have hPY : (markedTripleOf K (CategoryTheory.Limits.pullback p (specMapField k K f))
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))).dim
      ≤ max (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f))) :=
    le_max_right _ _
  rw [B.bodySeq_stage k X p I E
      (le_max_left (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f)))),
    B.bodySeq_stage K (CategoryTheory.Limits.pullback p (specMapField k K f))
      (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f)))
      (le_max_right (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p (specMapField k K f))))]
  exact (B.stageOut_maxOrderRed_spec hB
      (max (schemeDim X)
        (schemeDim (CategoryTheory.Limits.pullback p
          (specMapField k K f))))).strictPullback_of_baseChange
    (markedTripleOf k X p I E) hV hPX K f hV' hPY

private theorem bodySeq_final (B : AlgorithmRules.{u}) (hB : B.Correct)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E) :
    (B.bodySeq k X p I E).finalIdeal = ⊤ := by
  have hV := markedTripleOf_valid k X p I hI E hE
  have hP : (markedTripleOf k X p I E).dim ≤ schemeDim X := le_refl _
  have hres : MarkedBlowupSeq.Resolves (B.bodySeq k X p I E) :=
    (B.stageOut_maxOrderRed_spec hB (schemeDim X)).resolves (markedTripleOf k X p I E) hV hP
  have h1 : Hironaka.coSupport (B.bodySeq k X p I E).finalIdeal 1 = ∅ :=
    (MarkedBlowupSeq.resolves_iff (B.bodySeq k X p I E)).mp hres
  apply (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).mpr
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hx' : x ∈ Hironaka.coSupport (B.bodySeq k X p I E).finalIdeal 1 :=
    (mem_coSupport_one_iff (B.bodySeq k X p I E).finalIdeal x).mpr hx
  rw [h1] at hx'
  exact hx'

theorem isPrincAlg_principalization (B : AlgorithmRules.{u}) (hB : B.Correct)
    (hrad : RadicalCenterProp.{u}) (hemb : PrincipalizationDef1.{u} B) :
    IsPrincAlg (B.principalization hrad) where
  pushforward := by
    intro k _ _ S X pS p _ _ _ _ _ _ j _ hjp c hc hcc I hI hIX hES hEX
    rw [B.principalization_toBlowupSeq hrad k S pS I hI [] hES,
      B.principalization_toBlowupSeq hrad k X p (imageIdeal j I) hIX [] hEX]
    exact hemb k S X pS p j hjp c hc hcc I hI hIX hES hEX
  base_change := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' hE'
    rw [B.principalization_toBlowupSeq hrad K
        (CategoryTheory.Limits.pullback p (specMapField k K f))
        (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))) hE',
      B.principalization_toBlowupSeq hrad k X p I hI E hE]
    exact B.bodySeq_baseChange hB k X p I hI E hE K f hI' hE'
  base_change_strict := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' hE'
    rw [B.principalization_toBlowupSeq hrad K
        (CategoryTheory.Limits.pullback p (specMapField k K f))
        (CategoryTheory.Limits.pullback.snd p (specMapField k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (specMapField k K f))) hE',
      B.principalization_toBlowupSeq hrad k X p I hI E hE]
    exact B.bodySeq_baseChange_strict hB k X p I hI E hE K f hI' hE'
  final_eq_top := by
    intro k _ _ X p _ _ _ I hI E hE
    rw [B.principalization_finalIdeal hrad k X p I hI E hE]
    exact B.bodySeq_final hB k X p I hI E hE
  smooth_pullback := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ hφ hI' hE'
    rw [B.principalization_toBlowupSeq hrad k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) hE',
      B.principalization_toBlowupSeq hrad k X p I hI E hE]
    exact B.bodySeq_smoothPullback hB k X p I hI E hE X' p' φ hφ hI' hE'
  smooth_pullback_strict := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ _ hφ hI' hE'
    rw [B.principalization_toBlowupSeq hrad k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) hE',
      B.principalization_toBlowupSeq hrad k X p I hI E hE]
    exact B.bodySeq_smoothPullback_strict hB k X p I hI E hE X' p' φ hφ hI' hE'

end AlgorithmRules

end Hironaka
