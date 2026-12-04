import MUBFullBridge.BraPerturbation

/-!
# Perturbing the second exterior power

The tensor calculation uses the Euclidean norm on entries. Applying a matrix to
each column has the same bound as applying it to one column. The antisymmetric
embedding counts each increasing pair twice in squared norm. This gives the
coefficient one in the perturbation of the exterior square.
-/
namespace MUBFullBridge.ExteriorPerturbation

noncomputable section
open WithLp
open scoped Matrix.Norms.L2Operator

abbrev Vec (α : Type*) := EuclideanSpace ℂ α
abbrev Pair (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Apply the matrix on the first index of a tensor. -/
def liftLeft (A : Matrix ι κ ℂ) (x : Vec (κ × μ)) : Vec (ι × μ) :=
  toLp 2 fun p => ∑ k, A p.1 k * x (k,p.2)

/-- Exchange the two tensor indices. -/
def flip (x : Vec (ι × κ)) : Vec (κ × ι) := toLp 2 fun p => x (p.2,p.1)

theorem flip_norm (x : Vec (ι × κ)) : ‖flip x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, flip]
  exact Finset.sum_comm

theorem liftLeft_bound [DecidableEq κ] (A : Matrix ι κ ℂ) (x : Vec (κ × μ)) :
    ‖liftLeft A x‖ ≤ ‖A‖ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  let col (j : μ) : Vec κ := toLp 2 fun k => x (k,j)
  have h (j : μ) : ‖A.toEuclideanLin (col j)‖ ^ 2 ≤ ‖A‖^2 * ‖col j‖ ^ 2 := by
    rw [← mul_pow]
    have h₁ : ‖A.toEuclideanLin (col j)‖ ≤ ‖A‖ * ‖col j‖ := A.l2_opNorm_mulVec (col j)
    exact pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, mul_pow,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm (f := fun k j => ‖x (k,j)‖^2),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hj := h j
  simp only [EuclideanSpace.norm_sq_eq] at hj
  change (∑ i, ‖∑ k, A i k * x (k,j)‖^2) ≤ _
  exact hj

/-- Apply a matrix to each of the two tensor indices. -/
def tensorAction (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ) (x : Vec (κ × ν)) : Vec (ι × μ) :=
  liftLeft A (flip (liftLeft B (flip x)))

theorem tensorAction_bound [DecidableEq κ] [DecidableEq ν]
    (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ) (x : Vec (κ × ν)) :
    ‖tensorAction A B x‖ ≤ ‖A‖ * ‖B‖ * ‖x‖ := by
  calc
    _ ≤ ‖A‖ * ‖flip (liftLeft B (flip x))‖ := liftLeft_bound _ _
    _ = ‖A‖ * ‖liftLeft B (flip x)‖ := by rw [flip_norm]
    _ ≤ ‖A‖ * (‖B‖ * ‖flip x‖) := mul_le_mul_of_nonneg_left (liftLeft_bound _ _) (norm_nonneg _)
    _ = _ := by rw [flip_norm, mul_assoc]

omit [Fintype ι] in
private theorem tensorAction_sub (A B : Matrix ι κ ℂ) (x : Vec (κ × κ)) :
    tensorAction A A x - tensorAction B B x =
      tensorAction (A-B) A x + tensorAction B (A-B) x := by
  ext p
  change (∑ i, A p.1 i * (∑ j, A p.2 j * x (i,j))) -
    (∑ i, B p.1 i * (∑ j, B p.2 j * x (i,j))) =
    (∑ i, (A p.1 i - B p.1 i) * (∑ j, A p.2 j * x (i,j))) +
    (∑ i, B p.1 i * (∑ j, (A p.2 j - B p.2 j) * x (i,j)))
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  abel

theorem tensorAction_change [DecidableEq κ] (A B : Matrix ι κ ℂ) (x : Vec (κ × κ)) :
    ‖tensorAction A A x - tensorAction B B x‖ ≤
      (‖A‖ + ‖B‖) * ‖A-B‖ * ‖x‖ := by
  rw [tensorAction_sub]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (tensorAction_bound _ _ _) (tensorAction_bound _ _ _)
    _ = _ := by ring

/-- Extend a list of strict upper triangular entries to an antisymmetric tensor. -/
def alternating {n : Nat} (z : Vec (Pair n)) : Vec (Fin n × Fin n) :=
  toLp 2 fun p => if h : p.1 < p.2 then z ⟨p,h⟩
    else if h' : p.2 < p.1 then -z ⟨(p.2,p.1),h'⟩ else 0

theorem alternating_swap {n : Nat} (z : Vec (Pair n)) (i j : Fin n) :
    alternating z (i,j) = -alternating z (j,i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [alternating, h, not_lt.mpr h.le]
  · simp [alternating]
  · simp [alternating, h, not_lt.mpr h.le]

theorem alternating_energy {n : Nat} (z : Vec (Pair n)) :
    ‖alternating z‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
  classical
  let upper (p : Fin n × Fin n) : ℝ := if h : p.1 < p.2 then ‖z ⟨p,h⟩‖^2 else 0
  have hsplit (i j : Fin n) : ‖alternating z (i,j)‖^2 = upper (i,j) + upper (j,i) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [alternating, upper, h, not_lt.mpr h.le]
    · simp [alternating, upper]
    · simp [alternating, upper, h, not_lt.mpr h.le]
  have hone : (∑ p, upper p) = ‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n => p.1 < p.2) upper]
    have ht (p : Pair n) : upper p.val = ‖z p‖^2 := dif_pos p.property
    have hf (p : {p : Fin n × Fin n // ¬ p.1 < p.2}) : upper p.val = 0 := dif_neg p.property
    simp only [ht, hf, Finset.sum_const_zero, add_zero]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => upper (j,i)), ← Fintype.sum_prod_type, hone]
  ring

/-- Push an alternating tensor forward and read its increasing pairs. The
coordinates are the ordinary two-by-two minors of the matrix. -/
def exteriorSquare {m n : Nat} (A : Matrix (Fin m) (Fin n) ℂ) (z : Vec (Pair n)) :
    Vec (Pair m) := toLp 2 fun p => tensorAction A A (alternating z) p.1

omit [Fintype ι] [Fintype μ] in
private theorem tensorAction_entry (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ)
    (x : Vec (κ × ν)) (i : ι) (j : μ) :
    tensorAction A B x (i,j) = ∑ a, ∑ b, A i a * B j b * x (a,b) := by
  change (∑ a, A i a * ∑ b, B j b * x (a,b)) = _
  simp only [Finset.mul_sum, mul_assoc]

private theorem push_swap {m n : Nat} (A : Matrix (Fin m) (Fin n) ℂ) (z : Vec (Pair n))
    (i j : Fin m) :
    tensorAction A A (alternating z) (i,j) = -tensorAction A A (alternating z) (j,i) := by
  rw [tensorAction_entry, tensorAction_entry, Finset.sum_comm (f := fun a b =>
    A j a * A i b * alternating z (a,b)), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [alternating_swap z a b]
  ring

theorem alternating_exteriorSquare {m n : Nat} (A : Matrix (Fin m) (Fin n) ℂ) (z : Vec (Pair n)) :
    alternating (exteriorSquare A z) = tensorAction A A (alternating z) := by
  ext ⟨i,j⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simp [alternating, h, exteriorSquare]
  · have hd := push_swap A z i i
    have hz : tensorAction A A (alternating z) (i,i) = 0 := by
      linear_combination (norm := ring_nf) (1 / 2 : ℂ) * hd
    rw [hz]
    simp [alternating]
  · simp [alternating, not_lt.mpr h.le, h, exteriorSquare]
    exact (push_swap A z i j).symm

private theorem alternating_sub {n : Nat} (y z : Vec (Pair n)) :
    alternating (y-z) = alternating y - alternating z := by
  ext ⟨i,j⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simp [alternating, h]
  · simp [alternating]
  · simp [alternating, not_lt.mpr h.le, h]; abel

/-- For transporting any exterior vector by a matrix, compare all inputs of the
same Euclidean norm. The cost is the Euclidean norm of the transported vector. -/
theorem exteriorSquare_bound {m n : Nat} (A : Matrix (Fin m) (Fin n) ℂ) (z : Vec (Pair n)) :
    ‖exteriorSquare A z‖ ≤ ‖A‖ ^ 2 * ‖z‖ := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (tensorAction_bound A A (alternating z)) 2
  rw [← alternating_exteriorSquare, alternating_energy, mul_pow, alternating_energy] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp
  nlinarith only [h]

/-- For transporting an exterior vector at fixed coordinates, compare any two
matrices of the same dimensions. The cost measures the change in Euclidean norm
of their outputs via the distance between the outputs. -/
theorem exteriorSquare_change {m n : Nat} (A B : Matrix (Fin m) (Fin n) ℂ) (z : Vec (Pair n)) :
    ‖exteriorSquare A z - exteriorSquare B z‖ ≤ (‖A‖ + ‖B‖) * ‖A-B‖ * ‖z‖ := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (tensorAction_change A B (alternating z)) 2
  rw [← alternating_exteriorSquare, ← alternating_exteriorSquare, ← alternating_sub,
    alternating_energy, mul_pow, alternating_energy] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [h]

#print axioms exteriorSquare_bound
#print axioms exteriorSquare_change

/-- Matrix of minors in lexicographic increasing-pair coordinates. -/
def exteriorMatrix {m n : Nat} (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Pair m) (Pair n) ℂ :=
  fun ij ab => A ij.val.1 ab.val.1 * A ij.val.2 ab.val.2 -
    A ij.val.1 ab.val.2 * A ij.val.2 ab.val.1

private theorem sum_upper {n : Nat} (f : Pair n → ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, if h : a < b then f ⟨(a,b),h⟩ else 0) = ∑ p, f p := by
  let g (p : Fin n × Fin n) := if h : p.1 < p.2 then f ⟨p,h⟩ else 0
  change (∑ a, ∑ b, g (a,b)) = _
  rw [← Fintype.sum_prod_type, ← Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin n × Fin n => p.1 < p.2) g]
  have ht (p : Pair n) : g p.val = f p := dif_pos p.property
  have hf (p : {p : Fin n × Fin n // ¬ p.1 < p.2}) : g p.val = 0 := dif_neg p.property
  simp only [ht, hf, Finset.sum_const_zero, add_zero]

theorem exteriorMatrix_apply {m n : Nat} (A : Matrix (Fin m) (Fin n) ℂ) (z : Vec (Pair n)) :
    (exteriorMatrix A).toEuclideanLin z = exteriorSquare A z := by
  ext ij
  change (∑ p, exteriorMatrix A ij p * z p) = tensorAction A A (alternating z) (ij.val.1,ij.val.2)
  rw [tensorAction_entry]
  let i := ij.val.1
  let j := ij.val.2
  let f (p : Pair n) := A i p.val.1 * A j p.val.2 * z p
  let g (p : Pair n) := A i p.val.2 * A j p.val.1 * z p
  have h (a b : Fin n) : A i a * A j b * alternating z (a,b) =
      (if h : a < b then f ⟨(a,b),h⟩ else 0) -
      (if h : b < a then g ⟨(b,a),h⟩ else 0) := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt.mpr h.le, alternating, f]
    · simp [alternating]
    · simp [h, not_lt.mpr h.le, alternating, g]
  change _ = ∑ a, ∑ b, A i a * A j b * alternating z (a,b)
  simp_rw [h, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => if h : b < a then g ⟨(b,a),h⟩ else 0),
    sum_upper f, sum_upper g, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp [exteriorMatrix, f, g, i, j, sub_mul]

theorem exteriorMatrix_norm {m n : Nat} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖exteriorMatrix A‖ ≤ ‖A‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro x
  change ‖(exteriorMatrix A).toEuclideanLin x‖ ≤ _
  rw [exteriorMatrix_apply]
  exact exteriorSquare_bound A x

theorem exteriorMatrix_norm_sub {m n : Nat} (A B : Matrix (Fin m) (Fin n) ℂ) :
    ‖exteriorMatrix A - exteriorMatrix B‖ ≤ (‖A‖ + ‖B‖) * ‖A-B‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖Matrix.toEuclideanLin (exteriorMatrix A - exteriorMatrix B) x‖ ≤ _
  rw [map_sub, LinearMap.sub_apply, exteriorMatrix_apply, exteriorMatrix_apply]
  exact exteriorSquare_change A B x

#print axioms exteriorMatrix_norm
#print axioms exteriorMatrix_norm_sub

end
end MUBFullBridge.ExteriorPerturbation
