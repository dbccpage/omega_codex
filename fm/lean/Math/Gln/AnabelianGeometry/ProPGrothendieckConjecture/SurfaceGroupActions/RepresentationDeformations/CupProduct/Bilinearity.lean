import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix

section
variable {R : Type} [Ring R]

def upperTriangularThree (r x y w : R) : Matrix (Fin 3) (Fin 3) R := !![r, x, w; 0, r, y; 0, 0, r]

theorem upperTriangularThree_mul (r x y w r' x' y' w' : R) : upperTriangularThree r x y w * upperTriangularThree r' x' y' w' =
    upperTriangularThree (r * r') (r * x' + x * r') (r * y' + y * r') (r * w' + x * y' + w * r') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularThree, Matrix.mul_apply, Fin.sum_univ_three]

theorem upperTriangularThree_one : upperTriangularThree (1 : R) 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularThree]

theorem ringInverse_eq_of_mul_eq_one {M N : R} (h : IsUnit M) (e : M * N = 1) : Ring.inverse M = N := by
  calc Ring.inverse M = Ring.inverse M * (M * N) := by rw [e, mul_one]
    _ = N := by rw [← mul_assoc, Ring.inverse_mul_cancel _ h, one_mul]

theorem map_ringInverse_of_isUnit {S S' : Type} [Ring S] [Ring S'] (φ : S →+* S') {M : S} (h : IsUnit M) :
    φ (Ring.inverse M) = Ring.inverse (φ M) :=
  (ringInverse_eq_of_mul_eq_one (h.map φ) (by rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one])).symm

theorem upperTriangularThree_isUnit_and_inverse {r : R} (h : IsUnit r) (x y w : R) : IsUnit (upperTriangularThree r x y w) ∧
    Ring.inverse (upperTriangularThree r x y w) = upperTriangularThree (Ring.inverse r) (-(Ring.inverse r * x * Ring.inverse r))
      (-(Ring.inverse r * y * Ring.inverse r))
      (Ring.inverse r * x * Ring.inverse r * y * Ring.inverse r - Ring.inverse r * w * Ring.inverse r) := by
  set s := Ring.inverse r
  have h1 : r * s = 1 := Ring.mul_inverse_cancel r h
  have h2 : s * r = 1 := Ring.inverse_mul_cancel r h
  have e1 : upperTriangularThree r x y w * upperTriangularThree s (-(s * x * s)) (-(s * y * s)) (s * x * s * y * s - s * w * s) = 1 := by
    rw [upperTriangularThree_mul, ← upperTriangularThree_one]
    congr 1
    · simp only [mul_neg, ← mul_assoc, h1, one_mul, neg_add_cancel]
    · simp only [mul_neg, ← mul_assoc, h1, one_mul, neg_add_cancel]
    · simp only [mul_neg, mul_sub, ← mul_assoc, h1, one_mul]; abel
  have e2 : upperTriangularThree s (-(s * x * s)) (-(s * y * s)) (s * x * s * y * s - s * w * s) * upperTriangularThree r x y w = 1 := by
    rw [upperTriangularThree_mul, ← upperTriangularThree_one]
    congr 1
    · simp only [neg_mul, mul_assoc, h2, mul_one, add_neg_cancel]
    · simp only [neg_mul, mul_assoc, h2, mul_one, add_neg_cancel]
    · simp only [neg_mul, sub_mul, mul_assoc, h2, mul_one]; abel
  exact ⟨⟨⟨_, _, e1, e2⟩, rfl⟩, ringInverse_eq_of_mul_eq_one ⟨⟨_, _, e1, e2⟩, rfl⟩ e1⟩

end

section
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {g : ℕ}

def triangularCommutatorFactor (r x y : Fin g ⊕ Fin g → Matrix n n A) (i : Fin g) : Matrix (Fin 3) (Fin 3) (Matrix n n A) :=
  upperTriangularThree (r (.inl i)) (x (.inl i)) (y (.inl i)) 0 * upperTriangularThree (r (.inr i)) (x (.inr i)) (y (.inr i)) 0 *
    Ring.inverse (upperTriangularThree (r (.inl i)) (x (.inl i)) (y (.inl i)) 0) * Ring.inverse (upperTriangularThree (r (.inr i)) (x (.inr i)) (y (.inr i)) 0)

theorem cup_eq_trace_prod_corner (r x y : Fin g ⊕ Fin g → Matrix n n A) : cup r x y = ((List.ofFn (triangularCommutatorFactor r x y)).prod 0 2).trace := rfl

theorem cup_one_eq_trace_mu (x y : Fin g ⊕ Fin g → Matrix n n A) : cup 1 x y = (mu x y).trace := by
  have e : ∀ i, triangularCommutatorFactor 1 x y i = upperTriangularThree 1 0 0 (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := by
    intro i
    simp only [triangularCommutatorFactor, Pi.one_apply, (upperTriangularThree_isUnit_and_inverse isUnit_one _ _ _).2, Ring.inverse_one, upperTriangularThree_mul]
    congr 1 <;> noncomm_ring
  have l : ∀ L : List (Matrix n n A), (L.map fun w => upperTriangularThree 1 0 0 w).prod = upperTriangularThree 1 0 0 L.sum := by
    intro L; induction L with
    | nil => simp [upperTriangularThree_one]
    | cons w L ih => simp [ih, upperTriangularThree_mul, add_comm]
  have m : (List.ofFn fun i => upperTriangularThree (1 : Matrix n n A) 0 0 (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))) =
      (List.ofFn fun i => x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)).map fun w => upperTriangularThree 1 0 0 w := by
    rw [List.map_ofFn]; rfl
  rw [cup_eq_trace_prod_corner, funext e, m, l, List.sum_ofFn]
  simp [upperTriangularThree, mu]

def IsCupProductMatrixForm (Q : (Fin g ⊕ Fin g → Matrix n n A) → (Fin g ⊕ Fin g → Matrix n n A) → Matrix (Fin 3) (Fin 3) (Matrix n n A)) : Prop :=
  ∃ (c : Matrix n n A) (X Y : (Fin g ⊕ Fin g → Matrix n n A) →ₗ[A] Matrix n n A)
    (W : (Fin g ⊕ Fin g → Matrix n n A) →ₗ[A] (Fin g ⊕ Fin g → Matrix n n A) →ₗ[A] Matrix n n A),
    ∀ x y, Q x y = upperTriangularThree c (X x) (Y y) (W x y)

theorem triangular_bilinear_mul {Q Q' : (Fin g ⊕ Fin g → Matrix n n A) → (Fin g ⊕ Fin g → Matrix n n A) → Matrix (Fin 3) (Fin 3) (Matrix n n A)}
    (h : IsCupProductMatrixForm Q) (h' : IsCupProductMatrixForm Q') : IsCupProductMatrixForm (fun x y => Q x y * Q' x y) := by
  obtain ⟨c, X, Y, W, e⟩ := h
  obtain ⟨c', X', Y', W', e'⟩ := h'
  refine ⟨c * c', (LinearMap.mulLeft A c).comp X' + (LinearMap.mulRight A c').comp X,
    (LinearMap.mulLeft A c).comp Y' + (LinearMap.mulRight A c').comp Y,
    W'.compr₂ (LinearMap.mulLeft A c) + (LinearMap.mul A _).compl₁₂ X Y' + W.compr₂ (LinearMap.mulRight A c'), fun x y => ?_⟩
  dsimp only; rw [e, e', upperTriangularThree_mul]; simp

theorem triangular_bilinear_generator (r : Fin g ⊕ Fin g → Matrix n n A) (j : Fin g ⊕ Fin g) : IsCupProductMatrixForm (fun x y => upperTriangularThree (r j) (x j) (y j) 0) :=
  ⟨r j, LinearMap.proj j, LinearMap.proj j, 0, fun x y => by simp⟩

theorem triangular_bilinear_inverse (r : Fin g ⊕ Fin g → Matrix n n A) (j : Fin g ⊕ Fin g) (h : IsUnit (r j)) :
    IsCupProductMatrixForm (fun x y => Ring.inverse (upperTriangularThree (r j) (x j) (y j) 0)) := by
  set s := Ring.inverse (r j)
  refine ⟨s, -((LinearMap.mulLeft A s).comp ((LinearMap.mulRight A s).comp (LinearMap.proj j))),
    -((LinearMap.mulLeft A s).comp ((LinearMap.mulRight A s).comp (LinearMap.proj j))),
    (LinearMap.mul A _).compl₁₂ ((LinearMap.mulLeft A s).comp ((LinearMap.mulRight A s).comp (LinearMap.proj j)))
      ((LinearMap.mulRight A s).comp (LinearMap.proj j)), fun x y => ?_⟩
  dsimp only; rw [(upperTriangularThree_isUnit_and_inverse h _ _ _).2]; simp [mul_assoc, s]

theorem triangular_bilinear_commutatorFactor (r : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) (i : Fin g) : IsCupProductMatrixForm (fun x y => triangularCommutatorFactor r x y i) :=
  triangular_bilinear_mul (triangular_bilinear_mul (triangular_bilinear_mul (triangular_bilinear_generator r _) (triangular_bilinear_generator r _)) (triangular_bilinear_inverse r _ (hr _))) (triangular_bilinear_inverse r _ (hr _))

theorem triangular_bilinear_list_prod (Q : Fin g → (Fin g ⊕ Fin g → Matrix n n A) → (Fin g ⊕ Fin g → Matrix n n A) → Matrix (Fin 3) (Fin 3) (Matrix n n A))
    (hQ : ∀ i, IsCupProductMatrixForm (Q i)) (l : List (Fin g)) : IsCupProductMatrixForm (fun x y => (l.map fun i => Q i x y).prod) := by
  induction l with
  | nil => exact ⟨1, 0, 0, 0, fun x y => by simp [upperTriangularThree_one]⟩
  | cons i l ih => simp only [List.map_cons, List.prod_cons]; exact triangular_bilinear_mul (hQ i) ih

theorem exists_bilinear_eq_cup (r : Fin g ⊕ Fin g → Matrix n n A) (hr : ∀ i, IsUnit (r i)) :
    ∃ W : (Fin g ⊕ Fin g → Matrix n n A) →ₗ[A] (Fin g ⊕ Fin g → Matrix n n A) →ₗ[A] A, ∀ x y, cup r x y = W x y := by
  obtain ⟨c, X, Y, W, e⟩ := triangular_bilinear_list_prod (fun i x y => triangularCommutatorFactor r x y i) (triangular_bilinear_commutatorFactor r hr) (List.finRange g)
  refine ⟨W.compr₂ (Matrix.traceLinearMap n A A), fun x y => ?_⟩
  have e2 := e x y; dsimp only at e2
  rw [cup_eq_trace_prod_corner, List.ofFn_eq_map, e2]; simp [upperTriangularThree]

end
end ProPGrothendieck.SurfaceGroupOuterActions.B
