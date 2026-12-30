import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace PhiRecurrenceOperators
variable {n : ℕ}

theorem op_zero (r i : Fin n) : op r i (0 : W n → IntLaurentPolynomialRing n) = 0 := by
  funext M; simp [op]

theorem op_comm (r i j : Fin n) (a : W n → IntLaurentPolynomialRing n) : op r i (op r j a) = op r j (op r i a) := by
  funext M; simp only [op]; ring

theorem op_add (r i : Fin n) (a b : W n → IntLaurentPolynomialRing n) : op r i (a + b) = op r i a + op r i b := by
  funext M; simp only [op, Pi.add_apply]; ring

theorem op_mul (r i : Fin n) (c : IntLaurentPolynomialRing n) (a : W n → IntLaurentPolynomialRing n) :
    op r i (fun M => c * a M) = fun M => c * op r i a M := by
  funext M; simp only [op]; ring

theorem fold_comm (r i : Fin n) (L : List (Fin n)) (a : W n → IntLaurentPolynomialRing n) :
    op r i (L.foldr (op r) a) = L.foldr (op r) (op r i a) := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [List.foldr_cons]; rw [op_comm, ih]

theorem fold_zero (r : Fin n) (L : List (Fin n)) : L.foldr (op r) (0 : W n → IntLaurentPolynomialRing n) = 0 := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [List.foldr_cons]; rw [ih, op_zero]

theorem fold_add (r : Fin n) (L : List (Fin n)) (a b : W n → IntLaurentPolynomialRing n) :
    L.foldr (op r) (a + b) = L.foldr (op r) a + L.foldr (op r) b := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [List.foldr_cons]; rw [ih, op_add]

theorem fold_sum {ι : Type} (r : Fin n) (L : List (Fin n)) (S : Finset ι) (a : ι → W n → IntLaurentPolynomialRing n) :
    L.foldr (op r) (∑ s ∈ S, a s) = ∑ s ∈ S, L.foldr (op r) (a s) := by
  induction S using Finset.induction_on with
  | empty => simpa using fold_zero r L
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, fold_add, ih]

theorem fold_mul (r : Fin n) (L : List (Fin n)) (c : IntLaurentPolynomialRing n) (a : W n → IntLaurentPolynomialRing n) :
    L.foldr (op r) (fun M => c * a M) = fun M => c * L.foldr (op r) a M := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [List.foldr_cons]; rw [ih, op_mul]

theorem fold_kill (r i : Fin n) (L : List (Fin n)) (hi : i ∈ L) (a : W n → IntLaurentPolynomialRing n)
    (ha : op r i a = 0) : L.foldr (op r) a = 0 := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hi with rfl | h
    · rw [fold_comm, ha, fold_zero]
    · rw [ih h, op_zero]

theorem op_term (s : Perm (Fin n)) (r : Fin n) (h : IntLaurentPolynomialRing n) :
    op r (s r) (fun β => act s (h * laurentMonomial₃ β)) = 0 := by
  funext M
  simp only [op, Pi.zero_apply, map_mul, act_laurentMonomial, permWeight_unitVector, laurentMonomial_add]
  ring

end PhiRecurrenceOperators

theorem recT : DifferenceOperatorsAnnihilate := by
  intro R B _ D n g _ r
  have key : (List.finRange n).foldr (op r) (fun M => Del n ^ g.m * g.Φ M) = 0 := by
    have e : (fun M => Del n ^ g.m * g.Φ M) =
        ∑ s : g.G, fun β => act (s : Perm (Fin n)) (g.h * laurentMonomial₃ β) := by
      funext M
      rw [g.hΦ M, Finset.sum_apply]
    rw [e, PhiRecurrenceOperators.fold_sum]
    exact Finset.sum_eq_zero fun s _ =>
      PhiRecurrenceOperators.fold_kill r ((s : Perm (Fin n)) r) _ (List.mem_finRange _) _ (PhiRecurrenceOperators.op_term _ r _)
  rw [PhiRecurrenceOperators.fold_mul] at key
  funext M
  have hM := congrFun key M
  exact (mul_eq_zero.1 hM).resolve_left (pow_ne_zero _ Del_ne_zero)

end SchurFunctorLifts
