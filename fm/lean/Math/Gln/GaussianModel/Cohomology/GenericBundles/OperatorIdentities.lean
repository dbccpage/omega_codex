import Gln.GaussianModel.Cohomology.GenericBundles.DiagonalTwists
import Gln.GaussianModel.Cohomology.GenericBundles.TwistedSum
import Gln.GaussianModel.Cohomology.GenericBundles.Defs

noncomputable section

namespace GaussianCohomology.Angles

open RamanujanBound RamanujanBound.Axes Matrix

variable {r L : ℕ}

variable (L) in
def move {B : Type} [Zero B] (P : ℕ → Prop) (f : ℕ → ℕ) (y : B) := rel (fun a b : Fin (L + 1) => P a ∧ b.1 = f a) y

theorem move_mul {B : Type} [Semiring B] (P Q f g) (y z : B) : move L P f y * move L Q g z = move L (fun a => P a ∧ f a ≤ L ∧ Q (f a)) (g <| f ·) (y * z) :=
  (rel_mul (by grind)).trans (rel_congr (fun a b => ⟨by grind, fun h => ⟨⟨f a, by grind⟩, by grind⟩⟩) rfl)

theorem one_eq_move {B : Type} [Semiring B] : 1 = move L (fun _ => True) (·) (1 : B) := by
  ext; simp only [one_apply, move, rel, of_apply]; grind

theorem coe_vertex (o t) : (vertex r L o t).1 = move L (· = t) (·) 1 := rel_congr (by grind) rfl

theorem coe_arrow (o i) : (arrow r L o i).1 = move L (fun _ => True) (· + 1) ((lines r).x i) := rel_congr (by grind) rfl

theorem rel_kronecker {A B : Type} [Semiring B] (P Q : A → A → Prop) (y z : B) :
    kroneckerMap (· * ·) (rel P y) (rel Q z) = rel (fun a b => P a.1 b.1 ∧ Q a.2 b.2) (y * z) := by
  ext; simp only [kroneckerMap_apply, rel, of_apply]; split_ifs <;> simp_all

variable (r L) in
def down (a : ℕ) : Ord (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (double (level r L (-1)) (level r L r)) :=
  ⟨kroneckerMap (· * ·) (move L (· = a) (fun _ => 0) 1) (move L (fun _ => True) (· + a) 1), by
    rw [move, move, rel_kronecker, one_mul]
    exact rel_mem (SetLike.one_mem_graded _) fun _ _ h => by ext; simp only [Pi.sub_apply, Pi.add_apply, level, Pi.zero_apply]; omega⟩

variable (r L) in
def rise (a : ℕ) : Ord (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (double (level r L (-1)) (level r L r)) :=
  ⟨kroneckerMap (· * ·) (move L (· = 0) (fun _ => a) 1) (move L (a ≤ ·) (· - a) 1), by
    rw [move, move, rel_kronecker, one_mul]
    exact rel_mem (SetLike.one_mem_graded _) fun _ _ h => by ext; simp only [Pi.sub_apply, Pi.add_apply, level, Pi.zero_apply]; omega⟩

theorem coe_inl (m : Ends r L (-1)) : (Ord.inl (g := level r L r) m).1 = kroneckerMap (· * ·) m.1 (move L (fun _ => True) (·) 1) := by rw [← one_eq_move]; rfl

theorem coe_inr (m : Ends r L r) : (Ord.inr (f := level r L (-1)) m).1 = kroneckerMap (· * ·) (move L (fun _ => True) (·) 1) m.1 := by rw [← one_eq_move]; rfl

macro "moves" : tactic => `(tactic| (
  ext1
  simp only [Subring.coe_mul, coe_inl, coe_inr, down, rise, coe_vertex, coe_arrow, ← mul_kronecker_mul, move_mul]
  simp only [move, rel_kronecker]
  exact rel_congr (by grind) (by ring)))

theorem isWindow (o) : IsWindow L (vertex r L o) (arrow r L o) := by
  refine ⟨⟨fun _ => by unfold IsIdempotentElem; moves, fun a b n => ?_⟩, fun l => ?_, fun _ _ => by moves, fun i => ?_, fun _ _ => by rw [commute_iff_eq]; moves⟩ <;>
    refine Subtype.ext (Matrix.ext fun _ _ => ?_) <;> simp only [Subring.coe_mul, coe_vertex, coe_arrow, move_mul] <;> exact ite_eq_right (by grind)

theorem sum_vertex (o) : ∑ a : Fin (L + 1), vertex r L o a = 1 := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  simp [Matrix.sum_apply, vertex, rel, Fin.val_inj, ite_and, one_apply, eq_comm (a := b), -Finset.sum_boole]

variable {k R S : Type} [CommRing k] [Ring R] [Ring S] [Algebra k R] {v : ℕ → R} {x : Fin (r + 1) → R}

theorem IsWindow.image (h : IsWindow L v x) (f : R →ₙ+* S) : IsWindow L (f <| v ·) (f <| x ·) :=
  ⟨⟨fun t => (h.idem.idem t).map f, fun a b n => by simp only [← map_mul, h.idem.ortho n, map_zero]⟩, fun l => by rw [h.zero l, map_zero],
    by simp only [← map_mul, h.next, implies_true], by simp only [← map_mul, h.first, map_zero, implies_true], fun i j => (h.commute i j).map f⟩

open scoped IsMulCommutative in
variable (k) in
theorem IsWindow.exists_poly (h : IsWindow L v x) : ∃ f : MvPolynomial (Fin (r + 1)) k →ₐ[k] R, ∀ i, f (.X i) = x i :=
  have := Algebra.isMulCommutative_adjoin k (s := .range x) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; first | exact h.commute i j | exact fun _ => h.commute i j)
  ⟨(Algebra.adjoin k (.range x)).val.comp (MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), by simp⟩

theorem IsWindow.lands {f : MvPolynomial (Fin (r + 1)) k →ₐ[k] R} (h : IsWindow L v (f <| .X ·)) {a b : ℕ} {y}
    (m : MvPolynomial.IsWeightedHomogeneous (fun _ => (1 : ℤ)) y (b - a)) : v a * f y * v b = v a * f y := by
  have pow (i n t) : v t * f (.X i) ^ n = f (.X i) ^ n * v (t + n) := by
    induction n with
    | zero => simp
    | succ n e => rw [pow_succ, ← mul_assoc, e, mul_assoc, h.next, mul_assoc, add_assoc]
  have mon (d c t) : v t * f (.monomial d c) = f (.monomial d c) * v (t + d.degree) := by
    induction d using Finsupp.induction generalizing t with
    | zero => simp [Algebra.commutes]
    | single_add i n d _ _ e => rw [MvPolynomial.monomial_single_add, map_mul, map_pow, ← mul_assoc, pow, mul_assoc, e]; simp [mul_assoc, add_assoc]
  induction m using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ p q => simp [mul_add, add_mul, p, q]
  | monomial d c e =>
    have : ((d.degree : ℕ) : ℤ) = b - a := by rw [← e]; simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]
    rw [mon, show a + d.degree = b by omega, mul_assoc, h.idem.idem]

end GaussianCohomology.Angles
