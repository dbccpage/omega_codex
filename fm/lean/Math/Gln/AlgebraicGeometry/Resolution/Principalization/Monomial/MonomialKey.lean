import Mathlib
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialStep

def IsMonomialIn {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure IsMonomialTriple (T : MarkedTriple.{u}) : Prop where
  valid : T.Valid
  monomial : IsMonomialIn T.boundary T.ideal

def sortedPositions {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem sortedPositions_def {n : ℕ} (J : Finset (Fin n)) :
    sortedPositions J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem mem_sortedPositions {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ sortedPositions J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [sortedPositions, List.mem_map, Finset.mem_sort]

structure Key (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def Key.sortedPositions {n : ℕ} (K : Key n) : List ℕ :=
  _root_.Hironaka.MonomialStep.sortedPositions K.positions

def Key.Lt {n n' : ℕ} (K : Key n) (K' : Key n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.sortedPositions K'.sortedPositions)))

def Key.Le {n n' : ℕ} (K : Key n) (K' : Key n') : Prop :=
  K.Lt K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.sortedPositions = K'.sortedPositions)

def Key.extend {n : ℕ} (K : Key n) : Key (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def key {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Key L.length where
  positions := chosenIndices I m L
  rank := minLevel I m L
  value := maxOrder I m L

@[simp] theorem key_positions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (key I m L).positions = chosenIndices I m L := rfl

@[simp] theorem key_rank {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (key I m L).rank = minLevel I m L := rfl

@[simp] theorem key_value {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (key I m L).value = maxOrder I m L := rfl

@[simp] theorem key_sortedPositions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (key I m L).sortedPositions = sortedPositions (chosenIndices I m L) := rfl

def KeyUnderSmooth : Prop :=
  ∀ (T : MarkedTriple.{u}), IsMonomialTriple T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      IsMonomialTriple (T.pullbackAlong Y q h) →
      ((minLevel (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (key T.ideal T.mult T.boundary).Le
            (key (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((key T.ideal T.mult T.boundary).rank =
              (key (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (key T.ideal T.mult T.boundary).value =
              (key (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (key T.ideal T.mult T.boundary).sortedPositions =
              (key (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).sortedPositions) →
          centerIdeal (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (centerIdeal T.ideal T.mult T.boundary).comap h) ∧
        ((centerIdeal T.ideal T.mult T.boundary).comap h = ⊤ →
          (key T.ideal T.mult T.boundary).Lt
              (key (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minLevel (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def LexInvariantUnderRelabel : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (sortedPositions J) (sortedPositions J') ↔
        List.Lex (· < ·) (sortedPositions (J.image f)) (sortedPositions (J'.image f)))

end MonomialStep

end Hironaka

end
