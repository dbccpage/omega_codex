import GR002.ExactRat

/-!
# General Finite-Dimensional Cochain Complex and Hodge Laplacians over `Q`

Generalizes `GR002.HodgeDiracSUSY` (which treated `Δ²` on `Rat³`) to arbitrary
finite dimensions `m, n, k : Nat` with cochain maps `d0 : Mat n m` and
`d1 : Mat k n` over exact rationals `Q` (`GR002.ExactRat`):
- `lap0 d0 = d0^T d0`, `lap1 d0 d1 = d0 d0^T + d1^T d1`, `lap2 d1 = d1 d1^T`
- `lap1_symmetric`: `transpose (lap1 d0 d1) = lap1 d0 d1`
- `quadForm_lap1_decomp`: `⟨v, Δ₁ v⟩ = ‖d0^T v‖₂² + ‖d1 v‖₂²`
- `quadForm_lap1_nonneg`: `0 ≤ ⟨v, Δ₁ v⟩`
- `hodge_kernel_iff_harmonic`: `Δ₁ v = 0 ↔ d0^T v = 0 ∧ d1 v = 0`
- `hodge_intertwining`: `d1 d0 = 0 → Δ₁ d0 = d0 Δ₀ ∧ d1 Δ₁ = Δ₂ d1`

Scope boundary: finite-dimensional exact-rational matrix algebra (`Mat`); does
**not** formalize continuous Hodge theory or spacetime supersymmetry.
AuthorityEffect: None.
-/

namespace GR002.HodgeComplexGeneral

open GR002.ExactRat

def lap0 {m n : Nat} (d0 : Mat n m) : Mat m m :=
  matMul (transpose d0) d0

def lap1 {m n k : Nat} (d0 : Mat n m) (d1 : Mat k n) : Mat n n :=
  matAdd (matMul d0 (transpose d0)) (matMul (transpose d1) d1)

def lap2 {n k : Nat} (d1 : Mat k n) : Mat k k :=
  matMul d1 (transpose d1)

theorem transpose_transpose {m n : Nat} (A : Mat m n) :
    transpose (transpose A) = A := rfl

theorem transpose_matAdd {m n : Nat} (A B : Mat m n) :
    transpose (matAdd A B) = matAdd (transpose A) (transpose B) := rfl

theorem matAdd_matMul_right {m k n : Nat} (A B : Mat m k) (C : Mat k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [← sumFin_add]
  congr 1; funext t; exact Q.add_mul (A i t) (B i t) (C t j)

theorem matMul_matAdd_left {m k n : Nat} (A : Mat m k) (B C : Mat k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [← sumFin_add]
  congr 1; funext t; exact Q.mul_add (A i t) (B t j) (C t j)

theorem matMul_zeroMat_right {m k n : Nat} (A : Mat m k) :
    matMul A (zeroMat k n) = zeroMat m n := by
  funext i j
  dsimp [matMul, zeroMat]
  apply sumOver_eq_zero_of_all_zero
  intro t _
  exact Q.mul_zero (A i t)

theorem matMul_zeroMat_left {m k n : Nat} (B : Mat k n) :
    matMul (zeroMat m k) B = zeroMat m n := by
  funext i j
  dsimp [matMul, zeroMat]
  apply sumOver_eq_zero_of_all_zero
  intro t _
  exact Q.zero_mul (B t j)

theorem matAdd_zeroMat_right {m n : Nat} (A : Mat m n) :
    matAdd A (zeroMat m n) = A := by
  funext i j
  dsimp [matAdd, zeroMat]
  exact Q.add_zero (A i j)

theorem matAdd_zeroMat_left {m n : Nat} (A : Mat m n) :
    matAdd (zeroMat m n) A = A := by
  funext i j
  dsimp [matAdd, zeroMat]
  exact Q.zero_add (A i j)

theorem mulVec_matAdd {m n : Nat} (A B : Mat m n) (v : QVec n) :
    mulVec (matAdd A B) v = vadd (mulVec A v) (mulVec B v) := by
  funext i
  dsimp [mulVec, matAdd, vadd]
  rw [← sumFin_add]
  congr 1; funext j; exact Q.add_mul (A i j) (B i j) (v j)

theorem mulVec_vzero {m n : Nat} (A : Mat m n) :
    mulVec A (vzero : QVec n) = (vzero : QVec m) := by
  funext i
  dsimp [mulVec, vzero]
  apply sumOver_eq_zero_of_all_zero
  intro j _
  exact Q.mul_zero (A i j)

theorem vadd_vzero_left {n : Nat} (v : QVec n) : vadd vzero v = v := by
  funext i; dsimp [vadd, vzero]; exact Q.zero_add (v i)

theorem vadd_vzero_right {n : Nat} (v : QVec n) : vadd v vzero = v := by
  funext i; dsimp [vadd, vzero]; exact Q.add_zero (v i)

theorem dotVec_vzero_right {n : Nat} (v : QVec n) : dotVec v vzero = 0 := by
  dsimp [dotVec, vzero]
  apply sumOver_eq_zero_of_all_zero
  intro i _
  exact Q.mul_zero (v i)

/-- Symmetry of the discrete 1-form Hodge Laplacian: `Δ₁ᵀ = Δ₁`. -/
theorem lap1_symmetric {m n k : Nat} (d0 : Mat n m) (d1 : Mat k n) :
    transpose (lap1 d0 d1) = lap1 d0 d1 := by
  dsimp [lap1]
  rw [transpose_matAdd, transpose_matMul, transpose_matMul, transpose_transpose, transpose_transpose]

/-- Quadratic form decomposition: `⟨v, Δ₁ v⟩ = ⟨d0ᵀ v, d0ᵀ v⟩ + ⟨d1 v, d1 v⟩`. -/
theorem quadForm_lap1_decomp {m n k : Nat} (d0 : Mat n m) (d1 : Mat k n) (v : QVec n) :
    quadForm v (lap1 d0 d1) =
      dotVec (mulVec (transpose d0) v) (mulVec (transpose d0) v) +
      dotVec (mulVec d1 v) (mulVec d1 v) := by
  dsimp [quadForm, lap1]
  rw [mulVec_matAdd, dotVec_add_right, mulVec_matMul, mulVec_matMul]
  have h1 : dotVec v (mulVec d0 (mulVec (transpose d0) v)) =
      dotVec (mulVec (transpose d0) v) (mulVec (transpose d0) v) :=
    dotVec_mulVec_transpose v d0 (mulVec (transpose d0) v)
  have h2 : dotVec v (mulVec (transpose d1) (mulVec d1 v)) =
      dotVec (mulVec d1 v) (mulVec d1 v) := by
    rw [dotVec_mulVec_transpose, transpose_transpose]
  rw [h1, h2]

/-- Positive semidefiniteness of `Δ₁`: `0 ≤ ⟨v, Δ₁ v⟩`. -/
theorem quadForm_lap1_nonneg {m n k : Nat} (d0 : Mat n m) (d1 : Mat k n) (v : QVec n) :
    0 ≤ quadForm v (lap1 d0 d1) := by
  rw [quadForm_lap1_decomp]
  exact Q.add_nonneg (dotVec_self_nonneg _) (dotVec_self_nonneg _)

/-- Hodge harmonicity equivalence: `Δ₁ v = 0 ↔ d0ᵀ v = 0 ∧ d1 v = 0`. -/
theorem hodge_kernel_iff_harmonic {m n k : Nat} (d0 : Mat n m) (d1 : Mat k n) (v : QVec n) :
    mulVec (lap1 d0 d1) v = vzero ↔
      mulVec (transpose d0) v = vzero ∧ mulVec d1 v = vzero := by
  constructor
  · intro hker
    have hq : quadForm v (lap1 d0 d1) = 0 := by
      dsimp [quadForm]
      rw [hker, dotVec_vzero_right]
    rw [quadForm_lap1_decomp] at hq
    have ha := dotVec_self_nonneg (mulVec (transpose d0) v)
    have hb := dotVec_self_nonneg (mulVec d1 v)
    have ha0 : dotVec (mulVec (transpose d0) v) (mulVec (transpose d0) v) = 0 := by
      apply Q.le_antisymm _ ha
      have hle := Q.add_le_add_left hb (dotVec (mulVec (transpose d0) v) (mulVec (transpose d0) v))
      rw [Q.add_zero, hq] at hle
      exact hle
    have hb0 : dotVec (mulVec d1 v) (mulVec d1 v) = 0 := by
      rw [ha0, Q.zero_add] at hq
      exact hq
    exact ⟨(dotVec_self_eq_zero_iff _).mp ha0, (dotVec_self_eq_zero_iff _).mp hb0⟩
  · rintro ⟨h0, h1⟩
    dsimp [lap1]
    rw [mulVec_matAdd, mulVec_matMul, mulVec_matMul, h0, h1, mulVec_vzero, mulVec_vzero,
      vadd_vzero_left]

/-- Hodge intertwining identities when `d1 d0 = 0`:
`Δ₁ d0 = d0 Δ₀` and `d1 Δ₁ = Δ₂ d1`. -/
theorem hodge_intertwining {m n k : Nat} (d0 : Mat n m) (d1 : Mat k n)
    (hchain : matMul d1 d0 = zeroMat k m) :
    matMul (lap1 d0 d1) d0 = matMul d0 (lap0 d0) ∧
    matMul d1 (lap1 d0 d1) = matMul (lap2 d1) d1 := by
  constructor
  · dsimp [lap1, lap0]
    rw [matAdd_matMul_right, matMul_assoc, matMul_assoc, hchain,
      matMul_zeroMat_right, matAdd_zeroMat_right]
  · dsimp [lap1, lap2]
    rw [matMul_matAdd_left, ← matMul_assoc d1 d0 (transpose d0),
      ← matMul_assoc d1 (transpose d1) d1, hchain,
      matMul_zeroMat_left, matAdd_zeroMat_left]

end GR002.HodgeComplexGeneral
