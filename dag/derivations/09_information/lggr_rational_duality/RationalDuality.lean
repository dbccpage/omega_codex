import WitnessedDifference.PathSum
import WitnessedDifference.LocalCalculus
import WitnessedDifference.ConstructiveRationalHost

/-! C14's missing rational carrier extension. Finite sums, scalar absolute-value
laws and the constructed rational field are reused from Omega. No certificate
structure assumes weak duality, an optimum, or existence of a dual witness. -/
namespace LggrRationalDuality
open Lean.Grind Std WitnessedDifference
open Preorder OrderedAdd ConstructiveOrderedField LocalCalculus
universe u v w
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

def fieldCarrier : PathSum.AmpCarrier R where
  one := 1
  mul := (· * ·)
  mul_assoc := Semiring.mul_assoc
  one_mul := Semiring.one_mul
  mul_one := Semiring.mul_one
  zero := 0
  add := (· + ·)
  add_assoc := Semiring.add_assoc
  add_comm := Semiring.add_comm
  zero_add := AddCommMonoid.zero_add
  mul_add := Semiring.left_distrib
  add_mul := Semiring.right_distrib
  mul_zero := Semiring.mul_zero
  zero_mul := Semiring.zero_mul

abbrev sumF {E : Type v} (es : List E) (f : E → R) : R :=
  PathSum.sum fieldCarrier es f

theorem sum_mono {E : Type v} (es : List E) (f g : E → R)
    (h : ∀ e, f e ≤ g e) : sumF es f ≤ sumF es g := by
  induction es with
  | nil => exact le_refl 0
  | cons e es ih => exact add_le_add (h e) ih

theorem term_bound (z r weight : R) (box : mag z ≤ weight) :
    z*r ≤ weight*mag r :=
  le_trans (le_mag (z*r)) (by rw [mag_mul]; exact mul_le_right box (mag_nonneg r))

def dot {E : Type v} (es : List E) (z h : E → R) : R :=
  sumF es (fun e => z e*h e)

def matvec {E : Type v} {V : Type w} (vs : List V)
    (D : E → V → R) (x : V → R) : E → R :=
  fun e => sumF vs (fun j => D e j*x j)

def cost {E : Type v} {V : Type w} (es : List E) (vs : List V)
    (D : E → V → R) (h weight : E → R) (x : V → R) : R :=
  sumF es (fun e => weight e*mag (h e-matvec vs D x e))

theorem transpose_pairing {E : Type v} {V : Type w} (es : List E) (vs : List V)
    (D : E → V → R) (z : E → R) (x : V → R) :
    dot es z (matvec vs D x) =
      sumF vs (fun j => (sumF es (fun e => z e*D e j))*x j) := by
  unfold dot matvec
  calc
    sumF es (fun e => z e*sumF vs (fun j => D e j*x j)) =
        sumF es (fun e => sumF vs (fun j => (z e*D e j)*x j)) := by
      apply PathSum.sum_congr
      intro e
      calc
        z e*sumF vs (fun j => D e j*x j) =
            sumF vs (fun j => z e*(D e j*x j)) :=
          PathSum.mul_sum fieldCarrier vs (z e) _
        _ = sumF vs (fun j => (z e*D e j)*x j) :=
          PathSum.sum_congr fieldCarrier vs _ _ (fun j => (Semiring.mul_assoc _ _ _).symm)
    _ = sumF vs (fun j => sumF es (fun e => (z e*D e j)*x j)) :=
      PathSum.sum_swap fieldCarrier es vs _
    _ = sumF vs (fun j => (sumF es (fun e => z e*D e j))*x j) := by
      apply PathSum.sum_congr
      intro j
      exact (PathSum.sum_mul fieldCarrier es (x j) (fun e => z e*D e j)).symm

theorem matrix_annihilation {E : Type v} {V : Type w} (es : List E) (vs : List V)
    (D : E → V → R) (z : E → R)
    (transpose_zero : ∀ j, sumF es (fun e => z e*D e j) = 0) (x : V → R) :
    dot es z (matvec vs D x) = 0 := by
  rw [transpose_pairing]
  calc
    sumF vs (fun j => (sumF es (fun e => z e*D e j))*x j) = sumF vs (fun _ => 0) := by
      apply PathSum.sum_congr
      intro j
      rw [transpose_zero, Semiring.zero_mul]
    _ = 0 := PathSum.sum_zero fieldCarrier vs

theorem weak_duality {E : Type v} {V : Type w} (es : List E) (vs : List V)
    (D : E → V → R) (h weight z : E → R)
    (box : ∀ e, mag (z e) ≤ weight e)
    (transpose_zero : ∀ j, sumF es (fun e => z e*D e j) = 0) (x : V → R) :
    dot es z h ≤ cost es vs D h weight x := by
  have annihilation := matrix_annihilation es vs D z transpose_zero x
  have split_pairing : dot es z h =
      sumF es (fun e => z e*(h e-matvec vs D x e)) + dot es z (matvec vs D x) := by
    calc
      dot es z h = sumF es (fun e => z e*(h e-matvec vs D x e)+z e*matvec vs D x e) := by
        apply PathSum.sum_congr
        intro e
        show z e*h e = z e*(h e-matvec vs D x e)+z e*matvec vs D x e
        rw [ConstructiveOrderedField.mul_sub, AddCommGroup.sub_add_cancel]
      _ = sumF es (fun e => z e*(h e-matvec vs D x e)) + dot es z (matvec vs D x) :=
        PathSum.sum_add fieldCarrier es _ _
  rw [annihilation, Semiring.add_zero] at split_pairing
  rw [split_pairing]
  exact sum_mono es _ _ (fun e => term_bound _ _ _ (box e))

theorem zero_gap_optimal {E : Type v} {V : Type w} (es : List E) (vs : List V)
    (D : E → V → R) (h weight z : E → R)
    (box : ∀ e, mag (z e) ≤ weight e)
    (transpose_zero : ∀ j, sumF es (fun e => z e*D e j) = 0)
    (xstar : V → R) (zero_gap : cost es vs D h weight xstar = dot es z h) :
    ∀ x, cost es vs D h weight xstar ≤ cost es vs D h weight x := by
  intro x
  rw [zero_gap]
  exact weak_duality es vs D h weight z box transpose_zero x

theorem positive_dual_obstructs_repair {E : Type v} {V : Type w} (es : List E) (vs : List V)
    (D : E → V → R) (h z : E → R)
    (transpose_zero : ∀ j, sumF es (fun e => z e*D e j) = 0)
    (positive : 0 < dot es z h) : ¬ ∃ x, ∀ e, h e = matvec vs D x e := by
  rintro ⟨x,hx⟩
  have eq : dot es z h = dot es z (matvec vs D x) :=
    PathSum.sum_congr fieldCarrier es _ _ (fun e => congrArg (fun t => z e*t) (hx e))
  rw [matrix_annihilation es vs D z transpose_zero x] at eq
  rw [eq] at positive
  exact (ConstructiveOrderedField.not_lt_of_le (le_refl 0)) positive

open FiniteHermitianization
theorem rational_weak_duality (m n : Nat) (D : Fin m → Fin n → Q)
    (h weight z : Fin m → Q) (box : ∀ e, mag (z e) ≤ weight e)
    (transpose_zero : ∀ j, sumF (List.ofFn id) (fun e => z e*D e j) = 0)
    (x : Fin n → Q) :
    dot (List.ofFn id) z h ≤ cost (List.ofFn id) (List.ofFn id) D h weight x :=
  weak_duality _ _ D h weight z box transpose_zero x

#print axioms sum_mono
#print axioms term_bound
#print axioms transpose_pairing
#print axioms matrix_annihilation
#print axioms weak_duality
#print axioms zero_gap_optimal
#print axioms positive_dual_obstructs_repair
#print axioms rational_weak_duality
end LggrRationalDuality
