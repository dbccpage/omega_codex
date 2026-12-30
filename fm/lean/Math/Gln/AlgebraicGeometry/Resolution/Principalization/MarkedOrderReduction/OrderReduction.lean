import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSplit
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

noncomputable section

namespace Hironaka

section Splitting

variable {X : Scheme.{u}}

def splitPair (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    X.IdealSheafData × X.IdealSheafData :=
  if h : ∃ q : X.IdealSheafData × X.IdealSheafData, IsMonomialSplitting E I q.1 q.2 then
    h.choose
  else (⊤, I)

def monomialPart (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (splitPair E I).1

def nonMonomialPart (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (splitPair E I).2

theorem isMonomialSplitting_splitPair (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (h : ∃ q : X.IdealSheafData × X.IdealSheafData, IsMonomialSplitting E I q.1 q.2) :
    IsMonomialSplitting E I (monomialPart E I) (nonMonomialPart E I) := by
  unfold monomialPart nonMonomialPart splitPair
  rw [dif_pos h]
  exact h.choose_spec

end Splitting

section MaxOrder

variable {X : Scheme.{u}}

def maxOrderNat (N : X.IdealSheafData) : ℕ :=
  sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x}

def maxOrderOnNat (N : X.IdealSheafData) (S : Set ↥X) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x}

end MaxOrder

section Remark

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def remarkSeq (s : MarkedBlowupData p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : MarkedBlowupSeq (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    Option (MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : (BlowupData.ofSeq t.toBlowupSeq).IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length) then
    some ((BlowupData.ofSeq t.toBlowupSeq).toMarkedData (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def appendCall (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : MarkedBlowupSeq (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    MarkedBlowupData p I m E :=
  match remarkSeq s J μ t with
  | some d => s.concat d hinv
  | none => s

end Remark

section Algorithm

def topTriple (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) : MarkedTriple.{u} where
  base := T.base
  instField := T.instField
  scheme := s.obj s.length
  structMap := s.proj s.length ≫ T.structMap
  ideal := J
  mult := μ
  boundary := s.boundary s.length

def callStep (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    MarkedBlowupData T.structMap T.ideal T.mult T.boundary :=
  if h : (topTriple T s J μ).dim ≤ T.dim then
    appendCall hinv s J μ (rc (topTriple T s J μ) h)
  else s

def phaseOneLoop (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq) :
    ℕ → MarkedBlowupData T.structMap T.ideal T.mult T.boundary
  | 0 => emptyMarkedData T.structMap T.ideal T.mult T.boundary
  | n + 1 =>
    if T.mult ≤
          maxOrderNat (nonMonomialPart ((phaseOneLoop hinv T rc n).boundary
            (phaseOneLoop hinv T rc n).length)
            ((phaseOneLoop hinv T rc n).ideal (phaseOneLoop hinv T rc n).length)) ∧
        (coSupport
            (nonMonomialPart ((phaseOneLoop hinv T rc n).boundary
              (phaseOneLoop hinv T rc n).length)
              ((phaseOneLoop hinv T rc n).ideal (phaseOneLoop hinv T rc n).length))
            (maxOrderNat (nonMonomialPart ((phaseOneLoop hinv T rc n).boundary
              (phaseOneLoop hinv T rc n).length)
              ((phaseOneLoop hinv T rc n).ideal
                (phaseOneLoop hinv T rc n).length)))).Nonempty then
      callStep hinv T rc (phaseOneLoop hinv T rc n)
        (nonMonomialPart ((phaseOneLoop hinv T rc n).boundary
          (phaseOneLoop hinv T rc n).length)
          ((phaseOneLoop hinv T rc n).ideal (phaseOneLoop hinv T rc n).length))
        (maxOrderNat (nonMonomialPart ((phaseOneLoop hinv T rc n).boundary
          (phaseOneLoop hinv T rc n).length)
          ((phaseOneLoop hinv T rc n).ideal (phaseOneLoop hinv T rc n).length)))
    else phaseOneLoop hinv T rc n

def phaseOne (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq) :
    MarkedBlowupData T.structMap T.ideal T.mult T.boundary :=
  phaseOneLoop hinv T rc (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1)

def phaseTwoLoop (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq)
    (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    ℕ → MarkedBlowupData T.structMap T.ideal T.mult T.boundary
  | 0 => s₀
  | n + 1 =>
    if 1 ≤
        maxOrderOnNat
          (nonMonomialPart ((phaseTwoLoop hinv T rc s₀ n).boundary
            (phaseTwoLoop hinv T rc s₀ n).length)
            ((phaseTwoLoop hinv T rc s₀ n).ideal (phaseTwoLoop hinv T rc s₀ n).length))
          (coSupport ((phaseTwoLoop hinv T rc s₀ n).ideal
            (phaseTwoLoop hinv T rc s₀ n).length) T.mult) then
      callStep hinv T rc (phaseTwoLoop hinv T rc s₀ n)
        (nonMonomialPart ((phaseTwoLoop hinv T rc s₀ n).boundary
            (phaseTwoLoop hinv T rc s₀ n).length)
            ((phaseTwoLoop hinv T rc s₀ n).ideal (phaseTwoLoop hinv T rc s₀ n).length) ^ T.mult ⊔
          (phaseTwoLoop hinv T rc s₀ n).ideal (phaseTwoLoop hinv T rc s₀ n).length ^
            maxOrderOnNat
              (nonMonomialPart ((phaseTwoLoop hinv T rc s₀ n).boundary
                (phaseTwoLoop hinv T rc s₀ n).length)
                ((phaseTwoLoop hinv T rc s₀ n).ideal (phaseTwoLoop hinv T rc s₀ n).length))
              (coSupport ((phaseTwoLoop hinv T rc s₀ n).ideal
                (phaseTwoLoop hinv T rc s₀ n).length) T.mult))
        (T.mult *
          maxOrderOnNat
            (nonMonomialPart ((phaseTwoLoop hinv T rc s₀ n).boundary
              (phaseTwoLoop hinv T rc s₀ n).length)
              ((phaseTwoLoop hinv T rc s₀ n).ideal (phaseTwoLoop hinv T rc s₀ n).length))
            (coSupport ((phaseTwoLoop hinv T rc s₀ n).ideal
              (phaseTwoLoop hinv T rc s₀ n).length) T.mult))
    else phaseTwoLoop hinv T rc s₀ n

def phaseTwo (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq) :
    MarkedBlowupData T.structMap T.ideal T.mult T.boundary :=
  phaseTwoLoop hinv T rc (phaseOne hinv T rc)
    (maxOrderOnNat
      (nonMonomialPart ((phaseOne hinv T rc).boundary (phaseOne hinv T rc).length)
        ((phaseOne hinv T rc).ideal (phaseOne hinv T rc).length))
      (coSupport ((phaseOne hinv T rc).ideal (phaseOne hinv T rc).length) T.mult) + 1)

def orderRedData (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq) :
    MarkedBlowupData T.structMap T.ideal T.mult T.boundary :=
  (phaseTwo hinv T rc).concat
    (MarkedBlowupData.ofMarkedSeq
      (monomialPrincipalization hinv
        (topTriple T (phaseTwo hinv T rc)
          ((phaseTwo hinv T rc).ideal (phaseTwo hinv T rc).length) T.mult)))
    hinv

def orderRedAlg (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq) : T.Seq :=
  if coSupport T.ideal T.mult = ∅ then
    emptyMarkedSeq T.structMap T.ideal T.mult T.boundary
  else
    (orderRedData hinv T rc).toMarkedSeq

end Algorithm

end Hironaka

end
