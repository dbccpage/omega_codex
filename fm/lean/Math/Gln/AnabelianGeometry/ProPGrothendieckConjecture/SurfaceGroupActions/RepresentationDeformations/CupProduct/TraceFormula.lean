import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ConjugationInvariance

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix

section
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {G : Type} [Group G]

def cornerUnipotent (W : Matrix n n A) : Matrix (Fin 3) (Fin 3) (Matrix n n A) := upperTriangularThree 1 0 0 W
def triangularDerivationMatrix (r : G →* Matrix n n A) (D D' : G → Matrix n n A) (x : G) : Matrix (Fin 3) (Fin 3) (Matrix n n A) := upperTriangularThree (r x) (D x) (D' x) 0
def cupProductCochain₂ (r : G →* Matrix n n A) (D D' : G → Matrix n n A) (x y : G) : Matrix n n A := D x * D' y * r (x * y)⁻¹

variable (r : G →* Matrix n n A) {D D' : G → Matrix n n A}

theorem rep_mul_rep_inv (x : G) : r x * r x⁻¹ = 1 ∧ r x⁻¹ * r x = 1 := by
  constructor <;> rw [← map_mul] <;> simp

theorem isUnit_rep₂ (x : G) : IsUnit (r x) := ⟨⟨r x, r x⁻¹, (rep_mul_rep_inv r x).1, (rep_mul_rep_inv r x).2⟩, rfl⟩

theorem trace_rep_conj₂ (x : G) (W : Matrix n n A) : (r x * W * r x⁻¹).trace = W.trace := by
  rw [Matrix.trace_mul_cycle, (rep_mul_rep_inv r x).2, one_mul]

theorem cornerUnipotent_mul (W W' : Matrix n n A) : cornerUnipotent W * cornerUnipotent W' = cornerUnipotent (W + W') := by
  rw [cornerUnipotent, cornerUnipotent, upperTriangularThree_mul, cornerUnipotent]; congr 1 <;> simp [add_comm]

theorem triangularDerivationMatrix_mul_cornerUnipotent (x : G) (W : Matrix n n A) : triangularDerivationMatrix r D D' x * cornerUnipotent W = cornerUnipotent (r x * W * r x⁻¹) * triangularDerivationMatrix r D D' x := by
  simp only [cornerUnipotent, triangularDerivationMatrix, upperTriangularThree_mul]; congr 1 <;> simp [mul_assoc, (rep_mul_rep_inv r x).2]

theorem take_succ_ofFn {α : Type} {g : ℕ} (f : Fin g → α) (k : ℕ) (h : k < g) :
    (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, h⟩] := by
  simp [List.take_add_one, h]

variable (hD : ∀ x y, D (x * y) = D x * r y + r x * D y) (hD' : ∀ x y, D' (x * y) = D' x * r y + r x * D' y)
include hD hD'

theorem triangularDerivationMatrix_mul (x y : G) : triangularDerivationMatrix r D D' x * triangularDerivationMatrix r D D' y = cornerUnipotent (cupProductCochain₂ r D D' x y) * triangularDerivationMatrix r D D' (x * y) := by
  rw [cornerUnipotent, triangularDerivationMatrix, triangularDerivationMatrix, triangularDerivationMatrix, upperTriangularThree_mul, upperTriangularThree_mul]; congr 1
  · simp
  · simp [hD, add_comm]
  · simp [hD', add_comm]
  · simp only [mul_zero, zero_mul, add_zero, zero_add, cupProductCochain₂]
    rw [mul_assoc (D x * D' y), (rep_mul_rep_inv r (x * y)).2, mul_one]

theorem triangularDerivationMatrix_one : triangularDerivationMatrix r D D' 1 = 1 := by
  have h1 : D 1 = 0 := by have := hD 1 1; simpa using this
  have h2 : D' 1 = 0 := by have := hD' 1 1; simpa using this
  rw [triangularDerivationMatrix, h1, h2, map_one, upperTriangularThree_one]

theorem triangularDerivationMatrix_commutator (a b : G) : triangularDerivationMatrix r D D' a * triangularDerivationMatrix r D D' b * Ring.inverse (triangularDerivationMatrix r D D' a) * Ring.inverse (triangularDerivationMatrix r D D' b) =
    cornerUnipotent (cupProductCochain₂ r D D' a b - cupProductCochain₂ r D D' (a * b * a⁻¹ * b⁻¹) (b * a) - r (a * b * a⁻¹ * b⁻¹) * cupProductCochain₂ r D D' b a * r (a * b * a⁻¹ * b⁻¹)⁻¹) *
      triangularDerivationMatrix r D D' (a * b * a⁻¹ * b⁻¹) := by
  have u : ∀ x, IsUnit (triangularDerivationMatrix r D D' x) := fun x => (upperTriangularThree_isUnit_and_inverse (isUnit_rep₂ r x) _ _ _).1
  apply ((u b).mul (u a)).mul_right_cancel
  calc triangularDerivationMatrix r D D' a * triangularDerivationMatrix r D D' b * Ring.inverse (triangularDerivationMatrix r D D' a) * Ring.inverse (triangularDerivationMatrix r D D' b) * (triangularDerivationMatrix r D D' b * triangularDerivationMatrix r D D' a)
      = triangularDerivationMatrix r D D' a * triangularDerivationMatrix r D D' b * Ring.inverse (triangularDerivationMatrix r D D' a) * (Ring.inverse (triangularDerivationMatrix r D D' b) * triangularDerivationMatrix r D D' b) * triangularDerivationMatrix r D D' a := by
        simp only [mul_assoc]
    _ = triangularDerivationMatrix r D D' a * triangularDerivationMatrix r D D' b := by
        rw [Ring.inverse_mul_cancel _ (u b), mul_one, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ (u a), mul_one]
    _ = _ := by
        symm
        rw [triangularDerivationMatrix_mul r hD hD' b a, ← mul_assoc, mul_assoc (cornerUnipotent _), triangularDerivationMatrix_mul_cornerUnipotent, ← mul_assoc, cornerUnipotent_mul, mul_assoc, triangularDerivationMatrix_mul r hD hD' (a * b * a⁻¹ * b⁻¹) (b * a),
          ← mul_assoc, cornerUnipotent_mul, show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group, triangularDerivationMatrix_mul r hD hD' a b]
        congr 2; abel

theorem cy_trace_cup_product : IsTrivialActionTwoCocycle (fun x y => (D x * D' y * r (x * y)⁻¹).trace) := by
  intro x y z
  have e1 : r z * r (x * (y * z))⁻¹ = r (x * y)⁻¹ := by rw [← map_mul]; congr 1; group
  have e2 : r (x * (y * z))⁻¹ * r x = r (y * z)⁻¹ := by rw [← map_mul]; congr 1; group
  simp only
  rw [show x * y * z = x * (y * z) from mul_assoc x y z, hD x y, hD' y z]
  simp only [add_mul, mul_add, Matrix.trace_add, mul_assoc]
  rw [e1, Matrix.trace_mul_comm (r x)]
  simp only [mul_assoc]
  rw [e2]; abel

theorem cup_eq_cv_trace {g : ℕ} (a b : Fin g → G) (hrel : rel a b = 1) :
    cup (r ∘ Sum.elim a b) (D ∘ Sum.elim a b) (D' ∘ Sum.elim a b) = cv (fun x y => (D x * D' y * r (x * y)⁻¹).trace) a b := by
  let W : Fin g → Matrix n n A := fun i => cupProductCochain₂ r D D' (a i) (b i) - cupProductCochain₂ r D D' (cm a b i) (b i * a i) -
    r (cm a b i) * cupProductCochain₂ r D D' (b i) (a i) * r (cm a b i)⁻¹
  have hG : ∀ i, triangularCommutatorFactor (r ∘ Sum.elim a b) (D ∘ Sum.elim a b) (D' ∘ Sum.elim a b) i = cornerUnipotent (W i) * triangularDerivationMatrix r D D' (cm a b i) :=
    fun i => triangularDerivationMatrix_commutator r hD hD' (a i) (b i)
  let c : G → G → A := fun x y => (cupProductCochain₂ r D D' x y).trace
  let τ : ℕ → A := fun j => if h : j < g then c (a ⟨j, h⟩) (b ⟨j, h⟩) - c (b ⟨j, h⟩) (a ⟨j, h⟩) -
    c (cm a b ⟨j, h⟩) (b ⟨j, h⟩ * a ⟨j, h⟩) + c (pf a b ⟨j, h⟩) (cm a b ⟨j, h⟩) else 0
  have key : ∀ k, k ≤ g → ∃ V : Matrix n n A, ((List.ofFn (triangularCommutatorFactor (r ∘ Sum.elim a b) (D ∘ Sum.elim a b) (D' ∘ Sum.elim a b))).take k).prod =
      cornerUnipotent V * triangularDerivationMatrix r D D' ((List.ofFn (cm a b)).take k).prod ∧ V.trace = ∑ j ∈ Finset.range k, τ j := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, by simp [cornerUnipotent, upperTriangularThree_one, triangularDerivationMatrix_one r hD hD'], by simp⟩
    | succ k ih =>
      intro hk
      have lt : k < g := hk
      obtain ⟨V, e, t⟩ := ih lt.le
      refine ⟨V + r ((List.ofFn (cm a b)).take k).prod * W ⟨k, lt⟩ * r ((List.ofFn (cm a b)).take k).prod⁻¹ +
        cupProductCochain₂ r D D' ((List.ofFn (cm a b)).take k).prod (cm a b ⟨k, lt⟩), ?_, ?_⟩
      · rw [take_succ_ofFn _ k lt, take_succ_ofFn _ k lt, List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton, e, hG,
          ← mul_assoc, mul_assoc (cornerUnipotent V), triangularDerivationMatrix_mul_cornerUnipotent, ← mul_assoc, cornerUnipotent_mul, mul_assoc, triangularDerivationMatrix_mul r hD hD', ← mul_assoc, cornerUnipotent_mul]
      · rw [Matrix.trace_add, Matrix.trace_add, t, trace_rep_conj₂, Finset.sum_range_succ]
        simp only [τ, dif_pos lt, W, Matrix.trace_sub, trace_rep_conj₂, c, pf]
        abel
  obtain ⟨V, e, t⟩ := key g le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at e
  rw [show (List.ofFn (cm a b)).prod = 1 from hrel, triangularDerivationMatrix_one r hD hD', mul_one] at e
  rw [cup_eq_trace_prod_corner, e]
  rw [show cornerUnipotent V 0 2 = V from rfl]
  rw [t, ← Fin.sum_univ_eq_sum_range τ g, cv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [τ, dif_pos i.2]
  rfl
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
