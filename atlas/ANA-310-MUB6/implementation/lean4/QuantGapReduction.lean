import Model
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Order.Compact

/-!
# MUB.QuantGapReduction (`Q6-REDUCE`)

Formalizes Section 1 of `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/research/quantitative-gap/proof.md`:
1. Original-order 126-tuple enumeration (`tupleAt : Fin 126 → ...`) and left-unitary
   invariance (`origProb_left_unitary`, reducing `B₀` to `I` via `B₀ᴴ`).
2. Embedding of `(A, B, v)` into `Cube156 := Fin 156 → Set.Icc (-1 : ℝ) 1`.
3. The integer polynomial `q6ResidualPoly : MvPolynomial (Fin 156) ℤ`:
   - `evalReal_q6ResidualPoly_nonneg`
   - `evalReal_q6ResidualPoly_eq_input`
   - `evalReal_q6ResidualPoly_eq_zero_iff`
4. Coefficient-sum algebra (`l1Norm`, `l1Norm_mul_le`, `l1Norm_sq_le`) and exact bounds:
   - `q6ResidualPoly_totalDegree_le : q6ResidualPoly.totalDegree ≤ 8`
   - `q6ResidualPoly_l1Norm_le : l1Norm q6ResidualPoly ≤ 376692271`
   - `q6ResidualPoly_l1Norm_lt : l1Norm q6ResidualPoly < 10 ^ 9`

All theorems are proved unconditionally using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MUB

open scoped BigOperators
open MUBN6Full

noncomputable section

-- ============================================================================
-- Section 1: Original-Order 126-Tuple Enumeration & Left-Unitary Invariance
-- ============================================================================

/-- Fixed original-order enumeration of the 126 retained probabilities:
- `0..35`: `(0, 1, i, j)`
- `36..71`: `(0, 2, i, j)`
- `72..107`: `(1, 2, i, j)`
- `108..113`: `(0, 3, i, 0)`
- `114..119`: `(1, 3, i, 0)`
- `120..125`: `(2, 3, i, 0)` -/
def tupleAt (k : Fin 126) : Fin 4 × Fin 4 × Coord × Coord :=
  if h1 : k.val < 36 then
    (0, 1, ⟨k.val / 6, by omega⟩, ⟨k.val % 6, by omega⟩)
  else if h2 : k.val < 72 then
    (0, 2, ⟨(k.val - 36) / 6, by omega⟩, ⟨(k.val - 36) % 6, by omega⟩)
  else if h3 : k.val < 108 then
    (1, 2, ⟨(k.val - 72) / 6, by omega⟩, ⟨(k.val - 72) % 6, by omega⟩)
  else if h4 : k.val < 114 then
    (0, 3, ⟨k.val - 108, by omega⟩, 0)
  else if h5 : k.val < 120 then
    (1, 3, ⟨k.val - 114, by omega⟩, 0)
  else
    (2, 3, ⟨k.val - 120, by omega⟩, 0)

theorem tupleAt_lt (k : Fin 126) : (tupleAt k).1 < (tupleAt k).2.1 := by
  unfold tupleAt
  by_cases h1 : k.val < 36
  · simp only [h1, ↓reduceDIte]; exact (by decide : (0 : Fin 4) < 1)
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k.val < 72
    · simp only [h2, ↓reduceDIte]; exact (by decide : (0 : Fin 4) < 2)
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : k.val < 108
      · simp only [h3, ↓reduceDIte]; exact (by decide : (1 : Fin 4) < 2)
      · simp only [h3, ↓reduceDIte]
        by_cases h4 : k.val < 114
        · simp only [h4, ↓reduceDIte]; exact (by decide : (0 : Fin 4) < 3)
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : k.val < 120
          · simp only [h5, ↓reduceDIte]; exact (by decide : (1 : Fin 4) < 3)
          · simp only [h5, ↓reduceDIte]; exact (by decide : (2 : Fin 4) < 3)

/-- Squared overlap probability `|⟨b_{r,i}, b_{s,j}⟩|^2` for a quadruple `B`. -/
def origProb (B : Fin 4 → CMatrix) (t : Fin 4 × Fin 4 × Coord × Coord) : ℝ :=
  Complex.normSq (((B t.1).conjTranspose * B t.2.1) t.2.2.1 t.2.2.2)

theorem origProb_left_unitary {U : CMatrix} (hU : U.conjTranspose * U = 1)
    (B : Fin 4 → CMatrix) (t : Fin 4 × Fin 4 × Coord × Coord) :
    origProb (fun a => U * B a) t = origProb B t := by
  simp only [origProb, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.conjTranspose U (B t.2.1), hU, Matrix.one_mul]

-- ============================================================================
-- Section 2: 156 Real Coordinates, Cube156, Encode/Decode
-- ============================================================================

def idxA_re (i j : Coord) : Fin 156 := ⟨6 * i.val + j.val, by omega⟩
def idxA_im (i j : Coord) : Fin 156 := ⟨36 + 6 * i.val + j.val, by omega⟩
def idxB_re (i j : Coord) : Fin 156 := ⟨72 + 6 * i.val + j.val, by omega⟩
def idxB_im (i j : Coord) : Fin 156 := ⟨108 + 6 * i.val + j.val, by omega⟩
def idxV_re (i : Coord) : Fin 156 := ⟨144 + i.val, by omega⟩
def idxV_im (i : Coord) : Fin 156 := ⟨150 + i.val, by omega⟩

/-- The compact 156-dimensional unit cube `[-1, 1]^156`. -/
def Cube156 : Type := Fin 156 → Set.Icc (-1 : ℝ) 1

instance : TopologicalSpace Cube156 := Pi.topologicalSpace
instance : CompactSpace Cube156 := Pi.compactSpace
instance : Nonempty Cube156 := ⟨fun _ => ⟨0, by norm_num⟩⟩

/-- Decode a 156-coordinate real vector into `(A, B, v)`. -/
def decodeTriple (x : Fin 156 → ℝ) : CMatrix × CMatrix × (Coord → ℂ) :=
  (fun i j => ⟨x (idxA_re i j), x (idxA_im i j)⟩,
   fun i j => ⟨x (idxB_re i j), x (idxB_im i j)⟩,
   fun i => ⟨x (idxV_re i), x (idxV_im i)⟩)

/-- Encode `(A, B, v)` into `Fin 156 → ℝ`. -/
def encodeTriple (A B : CMatrix) (v : Coord → ℂ) (k : Fin 156) : ℝ :=
  if h1 : k.val < 36 then
    (A ⟨k.val / 6, by omega⟩ ⟨k.val % 6, by omega⟩).re
  else if h2 : k.val < 72 then
    (A ⟨(k.val - 36) / 6, by omega⟩ ⟨(k.val - 36) % 6, by omega⟩).im
  else if h3 : k.val < 108 then
    (B ⟨(k.val - 72) / 6, by omega⟩ ⟨(k.val - 72) % 6, by omega⟩).re
  else if h4 : k.val < 144 then
    (B ⟨(k.val - 108) / 6, by omega⟩ ⟨(k.val - 108) % 6, by omega⟩).im
  else if h5 : k.val < 150 then
    (v ⟨k.val - 144, by omega⟩).re
  else
    (v ⟨k.val - 150, by omega⟩).im

private lemma div6_of (i j : Coord) : (6 * i.val + j.val) / 6 = i.val := by omega
private lemma mod6_of (i j : Coord) : (6 * i.val + j.val) % 6 = j.val := by omega

@[simp] theorem encodeTriple_idxA_re (A B : CMatrix) (v : Coord → ℂ) (i j : Coord) :
    encodeTriple A B v (idxA_re i j) = (A i j).re := by
  have h1 : (idxA_re i j).val < 36 := by dsimp [idxA_re]; omega
  unfold encodeTriple
  rw [dif_pos h1]
  dsimp only [idxA_re]
  rw [show (⟨(6 * i.val + j.val) / 6, by omega⟩ : Coord) = i from Fin.ext (by dsimp; omega),
    show (⟨(6 * i.val + j.val) % 6, by omega⟩ : Coord) = j from Fin.ext (by dsimp; omega)]

@[simp] theorem encodeTriple_idxA_im (A B : CMatrix) (v : Coord → ℂ) (i j : Coord) :
    encodeTriple A B v (idxA_im i j) = (A i j).im := by
  have h1 : ¬ ((idxA_im i j).val < 36) := by dsimp [idxA_im]; omega
  have h2 : (idxA_im i j).val < 72 := by dsimp [idxA_im]; omega
  unfold encodeTriple
  rw [dif_neg h1, dif_pos h2]
  dsimp only [idxA_im]
  rw [show (⟨(36 + 6 * i.val + j.val - 36) / 6, by omega⟩ : Coord) = i from Fin.ext (by dsimp; omega),
    show (⟨(36 + 6 * i.val + j.val - 36) % 6, by omega⟩ : Coord) = j from Fin.ext (by dsimp; omega)]

@[simp] theorem encodeTriple_idxB_re (A B : CMatrix) (v : Coord → ℂ) (i j : Coord) :
    encodeTriple A B v (idxB_re i j) = (B i j).re := by
  have h1 : ¬ ((idxB_re i j).val < 36) := by dsimp [idxB_re]; omega
  have h2 : ¬ ((idxB_re i j).val < 72) := by dsimp [idxB_re]; omega
  have h3 : (idxB_re i j).val < 108 := by dsimp [idxB_re]; omega
  unfold encodeTriple
  rw [dif_neg h1, dif_neg h2, dif_pos h3]
  dsimp only [idxB_re]
  rw [show (⟨(72 + 6 * i.val + j.val - 72) / 6, by omega⟩ : Coord) = i from Fin.ext (by dsimp; omega),
    show (⟨(72 + 6 * i.val + j.val - 72) % 6, by omega⟩ : Coord) = j from Fin.ext (by dsimp; omega)]

@[simp] theorem encodeTriple_idxB_im (A B : CMatrix) (v : Coord → ℂ) (i j : Coord) :
    encodeTriple A B v (idxB_im i j) = (B i j).im := by
  have h1 : ¬ ((idxB_im i j).val < 36) := by dsimp [idxB_im]; omega
  have h2 : ¬ ((idxB_im i j).val < 72) := by dsimp [idxB_im]; omega
  have h3 : ¬ ((idxB_im i j).val < 108) := by dsimp [idxB_im]; omega
  have h4 : (idxB_im i j).val < 144 := by dsimp [idxB_im]; omega
  unfold encodeTriple
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
  dsimp only [idxB_im]
  rw [show (⟨(108 + 6 * i.val + j.val - 108) / 6, by omega⟩ : Coord) = i from Fin.ext (by dsimp; omega),
    show (⟨(108 + 6 * i.val + j.val - 108) % 6, by omega⟩ : Coord) = j from Fin.ext (by dsimp; omega)]

@[simp] theorem encodeTriple_idxV_re (A B : CMatrix) (v : Coord → ℂ) (i : Coord) :
    encodeTriple A B v (idxV_re i) = (v i).re := by
  have h1 : ¬ ((idxV_re i).val < 36) := by dsimp [idxV_re]; omega
  have h2 : ¬ ((idxV_re i).val < 72) := by dsimp [idxV_re]; omega
  have h3 : ¬ ((idxV_re i).val < 108) := by dsimp [idxV_re]; omega
  have h4 : ¬ ((idxV_re i).val < 144) := by dsimp [idxV_re]; omega
  have h5 : (idxV_re i).val < 150 := by dsimp [idxV_re]; omega
  unfold encodeTriple
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
  dsimp only [idxV_re]
  rw [show (⟨144 + i.val - 144, by omega⟩ : Coord) = i from Fin.ext (by dsimp; omega)]

@[simp] theorem encodeTriple_idxV_im (A B : CMatrix) (v : Coord → ℂ) (i : Coord) :
    encodeTriple A B v (idxV_im i) = (v i).im := by
  have h1 : ¬ ((idxV_im i).val < 36) := by dsimp [idxV_im]; omega
  have h2 : ¬ ((idxV_im i).val < 72) := by dsimp [idxV_im]; omega
  have h3 : ¬ ((idxV_im i).val < 108) := by dsimp [idxV_im]; omega
  have h4 : ¬ ((idxV_im i).val < 144) := by dsimp [idxV_im]; omega
  have h5 : ¬ ((idxV_im i).val < 150) := by dsimp [idxV_im]; omega
  unfold encodeTriple
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5]
  dsimp only [idxV_im]
  rw [show (⟨150 + i.val - 150, by omega⟩ : Coord) = i from Fin.ext (by dsimp; omega)]

private lemma complex_re_im_Icc_of_normSq_le_one {z : ℂ} (hz : Complex.normSq z ≤ 1) :
    z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Complex.normSq_apply] at hz
  have hre_sq : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
  have him_sq : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re]
  constructor <;> rw [Set.mem_Icc] <;> constructor <;> nlinarith

theorem unitary_entry_normSq_le_one {M : CMatrix} (hM : M.conjTranspose * M = 1) (i j : Coord) :
    Complex.normSq (M i j) ≤ 1 := by
  have hjj : (∑ k : Coord, star (M k j) * M k j) = 1 := by
    have h := congrArg (fun N : CMatrix => N j j) hM
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hsum : (∑ k : Coord, Complex.normSq (M k j)) = 1 := by
    apply Complex.ofReal_injective
    push_cast
    calc
      (∑ k : Coord, (Complex.normSq (M k j) : ℂ))
          = ∑ k : Coord, star (M k j) * M k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
      _ = 1 := hjj
  have hle : Complex.normSq (M i j) ≤ ∑ k : Coord, Complex.normSq (M k j) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (M k j)) (Finset.mem_univ i)
  linarith

theorem encodeTriple_mem_cube {A B : CMatrix} {v : Coord → ℂ}
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1)
    (hv : ∑ i : Coord, Complex.normSq (v i) = 1) (k : Fin 156) :
    encodeTriple A B v k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hv_le : ∀ i : Coord, Complex.normSq (v i) ≤ 1 := fun i =>
    hv ▸ Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  unfold encodeTriple
  split_ifs
  · exact (complex_re_im_Icc_of_normSq_le_one (unitary_entry_normSq_le_one hA _ _)).1
  · exact (complex_re_im_Icc_of_normSq_le_one (unitary_entry_normSq_le_one hA _ _)).2
  · exact (complex_re_im_Icc_of_normSq_le_one (unitary_entry_normSq_le_one hB _ _)).1
  · exact (complex_re_im_Icc_of_normSq_le_one (unitary_entry_normSq_le_one hB _ _)).2
  · exact (complex_re_im_Icc_of_normSq_le_one (hv_le _)).1
  · exact (complex_re_im_Icc_of_normSq_le_one (hv_le _)).2

-- ============================================================================
-- Section 3: Integer Residual Polynomial q6ResidualPoly
-- ============================================================================

abbrev Poly156 := MvPolynomial (Fin 156) ℤ

def dotPoly (ur ui vr vi : Coord → Poly156) : Poly156 × Poly156 :=
  (∑ k : Coord, (ur k * vr k + ui k * vi k),
   ∑ k : Coord, (ur k * vi k - ui k * vr k))

def normSqDotPoly (ur ui vr vi : Coord → Poly156) : Poly156 :=
  let d := dotPoly ur ui vr vi
  d.1 ^ 2 + d.2 ^ 2

def colARe (j : Coord) (k : Coord) : Poly156 := MvPolynomial.X (idxA_re k j)
def colAIm (j : Coord) (k : Coord) : Poly156 := MvPolynomial.X (idxA_im k j)
def colBRe (j : Coord) (k : Coord) : Poly156 := MvPolynomial.X (idxB_re k j)
def colBIm (j : Coord) (k : Coord) : Poly156 := MvPolynomial.X (idxB_im k j)
def vecVRe (k : Coord) : Poly156 := MvPolynomial.X (idxV_re k)
def vecVIm (k : Coord) : Poly156 := MvPolynomial.X (idxV_im k)

def gramErrorPoly (cre cim : Coord → Coord → Poly156) : Poly156 :=
  ∑ i : Coord, ∑ j : Coord,
    let d := dotPoly (cre i) (cim i) (cre j) (cim j)
    (d.1 - (if i = j then 1 else 0)) ^ 2 + d.2 ^ 2

def vecNormSqPoly : Poly156 :=
  ∑ k : Coord, (vecVRe k ^ 2 + vecVIm k ^ 2)

def probPoly (k : Fin 126) : Poly156 :=
  if h1 : k.val < 36 then
    let i : Coord := ⟨k.val / 6, by omega⟩
    let j : Coord := ⟨k.val % 6, by omega⟩
    colARe j i ^ 2 + colAIm j i ^ 2
  else if h2 : k.val < 72 then
    let i : Coord := ⟨(k.val - 36) / 6, by omega⟩
    let j : Coord := ⟨(k.val - 36) % 6, by omega⟩
    colBRe j i ^ 2 + colBIm j i ^ 2
  else if h3 : k.val < 108 then
    let i : Coord := ⟨(k.val - 72) / 6, by omega⟩
    let j : Coord := ⟨(k.val - 72) % 6, by omega⟩
    normSqDotPoly (colARe i) (colAIm i) (colBRe j) (colBIm j)
  else if h4 : k.val < 114 then
    let i : Coord := ⟨k.val - 108, by omega⟩
    vecVRe i ^ 2 + vecVIm i ^ 2
  else if h5 : k.val < 120 then
    let i : Coord := ⟨k.val - 114, by omega⟩
    normSqDotPoly (colARe i) (colAIm i) vecVRe vecVIm
  else
    let i : Coord := ⟨k.val - 120, by omega⟩
    normSqDotPoly (colBRe i) (colBIm i) vecVRe vecVIm

/-- The 156-variable integer residual polynomial `F` of `research/quantitative-gap/proof.md` §1. -/
def q6ResidualPoly : Poly156 :=
  gramErrorPoly colARe colAIm +
  gramErrorPoly colBRe colBIm +
  (vecNormSqPoly - 1) ^ 2 +
  ∑ k : Fin 126, (6 * probPoly k - 1) ^ 2

/-- Evaluate an integer `MvPolynomial` at `x : Fin 156 → ℝ`. -/
def evalReal (P : Poly156) (x : Fin 156 → ℝ) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) x P

private lemma evalReal_add (P Q : Poly156) (x : Fin 156 → ℝ) :
    evalReal (P + Q) x = evalReal P x + evalReal Q x :=
  MvPolynomial.eval₂_add _ _

private lemma evalReal_sub (P Q : Poly156) (x : Fin 156 → ℝ) :
    evalReal (P - Q) x = evalReal P x - evalReal Q x :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x).map_sub P Q

private lemma evalReal_mul (P Q : Poly156) (x : Fin 156 → ℝ) :
    evalReal (P * Q) x = evalReal P x * evalReal Q x :=
  MvPolynomial.eval₂_mul _ _

private lemma evalReal_pow (P : Poly156) (n : ℕ) (x : Fin 156 → ℝ) :
    evalReal (P ^ n) x = (evalReal P x) ^ n :=
  MvPolynomial.eval₂_pow _ _

private lemma evalReal_sum {ι : Type*} (s : Finset ι) (f : ι → Poly156) (x : Fin 156 → ℝ) :
    evalReal (∑ i ∈ s, f i) x = ∑ i ∈ s, evalReal (f i) x :=
  map_sum (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) f s

private lemma evalReal_X (k : Fin 156) (x : Fin 156 → ℝ) :
    evalReal (MvPolynomial.X k) x = x k :=
  MvPolynomial.eval₂_X _ _ _

private lemma evalReal_int (n : ℤ) (x : Fin 156 → ℝ) :
    evalReal (MvPolynomial.C n) x = (n : ℝ) :=
  MvPolynomial.eval₂_C _ _ _

private lemma evalReal_zero (x : Fin 156 → ℝ) : evalReal 0 x = 0 :=
  MvPolynomial.eval₂_zero _ _

private lemma evalReal_one (x : Fin 156 → ℝ) : evalReal 1 x = 1 :=
  MvPolynomial.eval₂_one _ _

private lemma evalReal_nat (n : ℕ) (x : Fin 156 → ℝ) : evalReal (n : Poly156) x = (n : ℝ) :=
  MvPolynomial.eval₂_natCast _ _ _

private lemma evalReal_six (x : Fin 156 → ℝ) : evalReal (6 : Poly156) x = 6 := by
  change evalReal ((6 : ℕ) : Poly156) x = 6
  rw [evalReal_nat]; norm_num

private lemma evalReal_dotPoly (ur ui vr vi : Coord → Poly156) (x : Fin 156 → ℝ)
    (u v : Coord → ℂ)
    (hur : ∀ k, evalReal (ur k) x = (u k).re) (hui : ∀ k, evalReal (ui k) x = (u k).im)
    (hvr : ∀ k, evalReal (vr k) x = (v k).re) (hvi : ∀ k, evalReal (vi k) x = (v k).im) :
    evalReal (dotPoly ur ui vr vi).1 x = (∑ k : Coord, star (u k) * v k).re ∧
    evalReal (dotPoly ur ui vr vi).2 x = (∑ k : Coord, star (u k) * v k).im := by
  simp only [dotPoly, evalReal_sum, evalReal_add, evalReal_sub, evalReal_mul,
    hur, hui, hvr, hvi, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> ring

private lemma evalReal_normSqDotPoly (ur ui vr vi : Coord → Poly156) (x : Fin 156 → ℝ)
    (u v : Coord → ℂ)
    (hur : ∀ k, evalReal (ur k) x = (u k).re) (hui : ∀ k, evalReal (ui k) x = (u k).im)
    (hvr : ∀ k, evalReal (vr k) x = (v k).re) (hvi : ∀ k, evalReal (vi k) x = (v k).im) :
    evalReal (normSqDotPoly ur ui vr vi) x = Complex.normSq (∑ k : Coord, star (u k) * v k) := by
  have hd := evalReal_dotPoly ur ui vr vi x u v hur hui hvr hvi
  simp only [normSqDotPoly, evalReal_add, evalReal_pow, hd.1, hd.2, Complex.normSq_apply]
  ring

private lemma evalReal_gramErrorPoly (M : CMatrix) (x : Fin 156 → ℝ)
    (cre cim : Coord → Coord → Poly156)
    (hre : ∀ j k, evalReal (cre j k) x = (M k j).re)
    (him : ∀ j k, evalReal (cim j k) x = (M k j).im) :
    evalReal (gramErrorPoly cre cim) x =
      ∑ i : Coord, ∑ j : Coord,
        ((((M.conjTranspose * M) i j).re - (if i = j then 1 else 0)) ^ 2 +
          (((M.conjTranspose * M) i j).im) ^ 2) := by
  simp only [gramErrorPoly, evalReal_sum, evalReal_add, evalReal_sub, evalReal_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hd := evalReal_dotPoly (cre i) (cim i) (cre j) (cim j) x
    (fun k => M k i) (fun k => M k j) (hre i) (him i) (hre j) (him j)
  have hmul : (∑ k : Coord, star (M k i) * M k j) = (M.conjTranspose * M) i j := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hd.1, hd.2, hmul]
  split_ifs with hij
  · simp [evalReal_one]
  · simp [evalReal_zero]

private lemma evalReal_vecNormSqPoly (x : Fin 156 → ℝ) (v : Coord → ℂ)
    (hvr : ∀ k, evalReal (vecVRe k) x = (v k).re)
    (hvi : ∀ k, evalReal (vecVIm k) x = (v k).im) :
    evalReal vecNormSqPoly x = ∑ k : Coord, Complex.normSq (v k) := by
  simp only [vecNormSqPoly, evalReal_sum, evalReal_add, evalReal_pow, hvr, hvi,
    Complex.normSq_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma evalReal_probPoly (x : Fin 156 → ℝ) (k : Fin 126) :
    let (A, B, v) := decodeTriple x
    evalReal (probPoly k) x =
      if h1 : k.val < 36 then
        Complex.normSq (A ⟨k.val / 6, by omega⟩ ⟨k.val % 6, by omega⟩)
      else if h2 : k.val < 72 then
        Complex.normSq (B ⟨(k.val - 36) / 6, by omega⟩ ⟨(k.val - 36) % 6, by omega⟩)
      else if h3 : k.val < 108 then
        Complex.normSq ((A.conjTranspose * B) ⟨(k.val - 72) / 6, by omega⟩ ⟨(k.val - 72) % 6, by omega⟩)
      else if h4 : k.val < 114 then
        Complex.normSq (v ⟨k.val - 108, by omega⟩)
      else if h5 : k.val < 120 then
        Complex.normSq (∑ r : Coord, star (A r ⟨k.val - 114, by omega⟩) * v r)
      else
        Complex.normSq (∑ r : Coord, star (B r ⟨k.val - 120, by omega⟩) * v r) := by
  set A := (decodeTriple x).1
  set B := (decodeTriple x).2.1
  set v := (decodeTriple x).2.2
  have hAre : ∀ j r, evalReal (colARe j r) x = (A r j).re := fun j r => by
    simp [colARe, evalReal_X, decodeTriple, A]
  have hAim : ∀ j r, evalReal (colAIm j r) x = (A r j).im := fun j r => by
    simp [colAIm, evalReal_X, decodeTriple, A]
  have hBre : ∀ j r, evalReal (colBRe j r) x = (B r j).re := fun j r => by
    simp [colBRe, evalReal_X, decodeTriple, B]
  have hBim : ∀ j r, evalReal (colBIm j r) x = (B r j).im := fun j r => by
    simp [colBIm, evalReal_X, decodeTriple, B]
  have hVre : ∀ r, evalReal (vecVRe r) x = (v r).re := fun r => by
    simp [vecVRe, evalReal_X, decodeTriple, v]
  have hVim : ∀ r, evalReal (vecVIm r) x = (v r).im := fun r => by
    simp [vecVIm, evalReal_X, decodeTriple, v]
  unfold probPoly
  dsimp only
  by_cases h1 : k.val < 36
  · simp only [h1, ↓reduceDIte]
    simp [evalReal_add, evalReal_pow, hAre, hAim, Complex.normSq_apply]; ring
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k.val < 72
    · simp only [h2, ↓reduceDIte]
      simp [evalReal_add, evalReal_pow, hBre, hBim, Complex.normSq_apply]; ring
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : k.val < 108
      · simp only [h3, ↓reduceDIte]
        rw [evalReal_normSqDotPoly _ _ _ _ x _ _ (hAre _) (hAim _) (hBre _) (hBim _)]
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, A, B]
      · simp only [h3, ↓reduceDIte]
        by_cases h4 : k.val < 114
        · simp only [h4, ↓reduceDIte]
          simp [evalReal_add, evalReal_pow, hVre, hVim, Complex.normSq_apply]; ring
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : k.val < 120
          · simp only [h5, ↓reduceDIte]
            exact evalReal_normSqDotPoly _ _ _ _ x _ _ (hAre _) (hAim _) hVre hVim
          · simp only [h5, ↓reduceDIte]
            exact evalReal_normSqDotPoly _ _ _ _ x _ _ (hBre _) (hBim _) hVre hVim

theorem evalReal_q6ResidualPoly_nonneg (x : Fin 156 → ℝ) :
    0 ≤ evalReal q6ResidualPoly x := by
  simp only [q6ResidualPoly, gramErrorPoly, evalReal_add, evalReal_sub, evalReal_pow,
    evalReal_sum, evalReal_one]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) (sq_nonneg _)) ?_
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact Finset.sum_nonneg fun k _ => sq_nonneg _

theorem evalReal_q6ResidualPoly_eq_input (B : Fin 4 → CMatrix)
    (hU : ∀ a : Fin 4, (B a).conjTranspose * B a = 1) :
    let A := (B 0).conjTranspose * B 1
    let B₂ := (B 0).conjTranspose * B 2
    let v : Coord → ℂ := fun i => ((B 0).conjTranspose * B 3) i 0
    evalReal q6ResidualPoly (encodeTriple A B₂ v) =
      ∑ k : Fin 126, (6 * origProb B (tupleAt k) - 1) ^ 2 := by
  intro A B₂ v
  let x := encodeTriple A B₂ v
  have hB0_comm : B 0 * (B 0).conjTranspose = 1 :=
    mul_eq_one_comm.mp (hU 0)
  have hU0_left : ((B 0).conjTranspose).conjTranspose * (B 0).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact hB0_comm
  have hA : A.conjTranspose * A = 1 := by
    dsimp [A]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 1),
      hU0_left, Matrix.one_mul, hU 1]
  have hB₂ : B₂.conjTranspose * B₂ = 1 := by
    dsimp [B₂]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 2),
      hU0_left, Matrix.one_mul, hU 2]
  have hB₃ : ((B 0).conjTranspose * B 3).conjTranspose * ((B 0).conjTranspose * B 3) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 3),
      hU0_left, Matrix.one_mul, hU 3]
  have hv_norm : (∑ i : Coord, Complex.normSq (v i)) = 1 := by
    have h00 : (∑ i : Coord, star (v i) * v i) = 1 := by
      have h := congrArg (fun M : CMatrix => M 0 0) hB₃
      rw [Matrix.mul_apply] at h
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h
      exact h
    apply Complex.ofReal_injective
    push_cast
    calc
      (∑ i : Coord, (Complex.normSq (v i) : ℂ))
          = ∑ i : Coord, star (v i) * v i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
      _ = 1 := h00
  have hAre : ∀ j r, evalReal (colARe j r) x = (A r j).re := fun j r => by
    simp [colARe, evalReal_X, x]
  have hAim : ∀ j r, evalReal (colAIm j r) x = (A r j).im := fun j r => by
    simp [colAIm, evalReal_X, x]
  have hBre : ∀ j r, evalReal (colBRe j r) x = (B₂ r j).re := fun j r => by
    simp [colBRe, evalReal_X, x]
  have hBim : ∀ j r, evalReal (colBIm j r) x = (B₂ r j).im := fun j r => by
    simp [colBIm, evalReal_X, x]
  have hVre : ∀ r, evalReal (vecVRe r) x = (v r).re := fun r => by
    simp [vecVRe, evalReal_X, x]
  have hVim : ∀ r, evalReal (vecVIm r) x = (v r).im := fun r => by
    simp [vecVIm, evalReal_X, x]
  have hGA : evalReal (gramErrorPoly colARe colAIm) x = 0 := by
    rw [evalReal_gramErrorPoly A x colARe colAIm hAre hAim, hA]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hGB : evalReal (gramErrorPoly colBRe colBIm) x = 0 := by
    rw [evalReal_gramErrorPoly B₂ x colBRe colBIm hBre hBim, hB₂]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hGV : evalReal ((vecNormSqPoly - 1) ^ 2) x = 0 := by
    rw [evalReal_pow, evalReal_sub, evalReal_vecNormSqPoly x v hVre hVim, hv_norm, evalReal_one]
    norm_num
  have hDec : decodeTriple x = (A, B₂, v) := by
    simp [decodeTriple, x]
  have hP : ∀ k : Fin 126, evalReal (probPoly k) x = origProb B (tupleAt k) := by
    intro k
    have hp := evalReal_probPoly x k
    rw [hDec] at hp
    dsimp only at hp
    rw [hp]
    have h0' : origProb (fun a => (B 0).conjTranspose * B a) (tupleAt k) =
        origProb B (tupleAt k) :=
      origProb_left_unitary hU0_left B (tupleAt k)
    rw [← h0']
    unfold origProb tupleAt
    rcases k with ⟨kv, hkv⟩
    dsimp only
    by_cases h1 : kv < 36
    · simp only [h1, ↓reduceDIte]
      rw [hU 0, Matrix.conjTranspose_one, Matrix.one_mul]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : kv < 72
      · simp only [h2, ↓reduceDIte]
        rw [hU 0, Matrix.conjTranspose_one, Matrix.one_mul]
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : kv < 108
        · simp only [h3, ↓reduceDIte]
          rfl
        · simp only [h3, ↓reduceDIte]
          by_cases h4 : kv < 114
          · simp only [h4, ↓reduceDIte]
            rw [hU 0, Matrix.conjTranspose_one, Matrix.one_mul]
          · simp only [h4, ↓reduceDIte]
            by_cases h5 : kv < 120
            · simp only [h5, ↓reduceDIte]
              rw [Matrix.mul_apply]
              simp only [Matrix.conjTranspose_apply]
              rfl
            · simp only [h5, ↓reduceDIte]
              rw [Matrix.mul_apply]
              simp only [Matrix.conjTranspose_apply]
              rfl
  rw [q6ResidualPoly, evalReal_add, evalReal_add, evalReal_add,
    hGA, hGB, hGV, zero_add, zero_add, zero_add, evalReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalReal_pow, evalReal_sub, evalReal_mul, evalReal_six, evalReal_one, hP k]

theorem evalReal_q6ResidualPoly_eq_zero_iff (x : Fin 156 → ℝ) :
    evalReal q6ResidualPoly x = 0 ↔
      let (A, B, v) := decodeTriple x
      MatrixMUBFamily ![1, A, B] ∧
      (∑ i : Coord, Complex.normSq (v i) = 1) ∧
      (∀ i : Coord, Complex.normSq (v i) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (A r c) * v r) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (B r c) * v r) = (1 : ℝ) / 6) := by
  set A := (decodeTriple x).1
  set B := (decodeTriple x).2.1
  set v := (decodeTriple x).2.2
  have hAre : ∀ j r, evalReal (colARe j r) x = (A r j).re := fun j r => by
    simp [colARe, evalReal_X, decodeTriple, A]
  have hAim : ∀ j r, evalReal (colAIm j r) x = (A r j).im := fun j r => by
    simp [colAIm, evalReal_X, decodeTriple, A]
  have hBre : ∀ j r, evalReal (colBRe j r) x = (B r j).re := fun j r => by
    simp [colBRe, evalReal_X, decodeTriple, B]
  have hBim : ∀ j r, evalReal (colBIm j r) x = (B r j).im := fun j r => by
    simp [colBIm, evalReal_X, decodeTriple, B]
  have hVre : ∀ r, evalReal (vecVRe r) x = (v r).re := fun r => by
    simp [vecVRe, evalReal_X, decodeTriple, v]
  have hVim : ∀ r, evalReal (vecVIm r) x = (v r).im := fun r => by
    simp [vecVIm, evalReal_X, decodeTriple, v]
  have hGram0 : ∀ (M : CMatrix) (cre cim : Coord → Coord → Poly156),
      (∀ j k, evalReal (cre j k) x = (M k j).re) →
      (∀ j k, evalReal (cim j k) x = (M k j).im) →
      (evalReal (gramErrorPoly cre cim) x = 0 ↔ M.conjTranspose * M = 1) := by
    intro M cre cim hre him
    rw [evalReal_gramErrorPoly M x cre cim hre him]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))]
    constructor
    · intro h
      ext i j
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        add_nonneg (sq_nonneg _) (sq_nonneg _))).mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
      have hre0 : (((M.conjTranspose * M) i j).re - (if i = j then 1 else 0)) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (((M.conjTranspose * M) i j).im)]) (sq_nonneg _)
      have him0 : (((M.conjTranspose * M) i j).im) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (((M.conjTranspose * M) i j).re - (if i = j then 1 else 0))]) (sq_nonneg _)
      apply Complex.ext
      · have hre' := sq_eq_zero_iff.mp hre0
        by_cases hij : i = j
        · subst hij; simpa [Matrix.one_apply, sub_eq_zero] using hre'
        · simpa [hij, Matrix.one_apply] using hre'
      · have him' := sq_eq_zero_iff.mp him0
        by_cases hij : i = j
        · subst hij; simpa [Matrix.one_apply] using him'
        · simpa [hij, Matrix.one_apply] using him'
    · intro hM i _
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hM]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hGA_nonneg : 0 ≤ evalReal (gramErrorPoly colARe colAIm) x := by
    rw [evalReal_gramErrorPoly A x colARe colAIm hAre hAim]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hGB_nonneg : 0 ≤ evalReal (gramErrorPoly colBRe colBIm) x := by
    rw [evalReal_gramErrorPoly B x colBRe colBIm hBre hBim]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hGV_nonneg : 0 ≤ evalReal ((vecNormSqPoly - 1) ^ 2) x := by
    rw [evalReal_pow]; exact sq_nonneg _
  have hGP_nonneg : 0 ≤ evalReal (∑ k : Fin 126, (6 * probPoly k - 1) ^ 2) x := by
    rw [evalReal_sum]
    exact Finset.sum_nonneg fun k _ => by rw [evalReal_pow]; exact sq_nonneg _
  have hSplit :
      evalReal q6ResidualPoly x = 0 ↔
        evalReal (gramErrorPoly colARe colAIm) x = 0 ∧
        evalReal (gramErrorPoly colBRe colBIm) x = 0 ∧
        evalReal ((vecNormSqPoly - 1) ^ 2) x = 0 ∧
        evalReal (∑ k : Fin 126, (6 * probPoly k - 1) ^ 2) x = 0 := by
    simp only [q6ResidualPoly, evalReal_add]
    constructor
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; linarith
  rw [hSplit, hGram0 A colARe colAIm hAre hAim, hGram0 B colBRe colBIm hBre hBim]
  have hV_iff : evalReal ((vecNormSqPoly - 1) ^ 2) x = 0 ↔ ∑ i : Coord, Complex.normSq (v i) = 1 := by
    rw [evalReal_pow, sq_eq_zero_iff, evalReal_sub, evalReal_vecNormSqPoly x v hVre hVim,
      evalReal_one, sub_eq_zero]
  rw [hV_iff]
  have hP_iff : evalReal (∑ k : Fin 126, (6 * probPoly k - 1) ^ 2) x = 0 ↔
      (∀ i j : Coord, Complex.normSq (A i j) = (1 : ℝ) / 6) ∧
      (∀ i j : Coord, Complex.normSq (B i j) = (1 : ℝ) / 6) ∧
      (∀ i j : Coord, Complex.normSq ((A.conjTranspose * B) i j) = (1 : ℝ) / 6) ∧
      (∀ i : Coord, Complex.normSq (v i) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (A r c) * v r) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (B r c) * v r) = (1 : ℝ) / 6) := by
    rw [evalReal_sum, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by rw [evalReal_pow]; exact sq_nonneg _)]
    have hprob16 : ∀ k : Fin 126,
        evalReal ((6 * probPoly k - 1) ^ 2) x = 0 ↔ evalReal (probPoly k) x = (1 : ℝ) / 6 := by
      intro k
      rw [evalReal_pow, sq_eq_zero_iff, evalReal_sub, evalReal_mul, evalReal_six, evalReal_one]
      constructor <;> intro hk <;> linarith
    constructor
    · intro hk
      have hk' : ∀ k : Fin 126, evalReal (probPoly k) x = (1 : ℝ) / 6 :=
        fun k => (hprob16 k).mp (hk k (Finset.mem_univ k))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j
        have h := evalReal_probPoly x ⟨6 * i.val + j.val, by omega⟩
        dsimp only at h
        rw [hk', dif_pos (by omega)] at h
        simpa [div6_of i j, mod6_of i j] using h.symm
      · intro i j
        have h := evalReal_probPoly x ⟨36 + 6 * i.val + j.val, by omega⟩
        dsimp only at h
        rw [hk', dif_neg (by omega), dif_pos (by omega)] at h
        have hd : (36 + 6 * i.val + j.val - 36) / 6 = i.val := by omega
        have hm : (36 + 6 * i.val + j.val - 36) % 6 = j.val := by omega
        simpa [hd, hm] using h.symm
      · intro i j
        have h := evalReal_probPoly x ⟨72 + 6 * i.val + j.val, by omega⟩
        dsimp only at h
        rw [hk', dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)] at h
        have hd : (72 + 6 * i.val + j.val - 72) / 6 = i.val := by omega
        have hm : (72 + 6 * i.val + j.val - 72) % 6 = j.val := by omega
        simpa [hd, hm] using h.symm
      · intro i
        have h := evalReal_probPoly x ⟨108 + i.val, by omega⟩
        dsimp only at h
        rw [hk', dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)] at h
        simpa using h.symm
      · intro c
        have h := evalReal_probPoly x ⟨114 + c.val, by omega⟩
        dsimp only at h
        rw [hk', dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_pos (by omega)] at h
        simpa using h.symm
      · intro c
        have h := evalReal_probPoly x ⟨120 + c.val, by omega⟩
        dsimp only at h
        rw [hk', dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega)] at h
        simpa using h.symm
    · rintro ⟨h1A, h1B, hAB, h1v, hAv, hBv⟩ k _
      rw [hprob16 k]
      have hp := evalReal_probPoly x k
      dsimp only at hp
      rw [hp]
      split_ifs
      · exact h1A _ _
      · exact h1B _ _
      · exact hAB _ _
      · exact h1v _
      · exact hAv _
      · exact hBv _
  rw [hP_iff]
  constructor
  · rintro ⟨hA, hB, hv, h1A, h1B, hAB, h1v, hAv, hBv⟩
    refine ⟨⟨?_, ?_⟩, hv, h1v, hAv, hBv⟩
    · intro a
      fin_cases a
      · change (1 : CMatrix).conjTranspose * 1 = 1
        rw [Matrix.conjTranspose_one, Matrix.one_mul]
      · exact hA
      · exact hB
    · intro a b hab i j
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · change Complex.normSq (((1 : CMatrix).conjTranspose * A) i j) = 1 / 6
        rw [Matrix.conjTranspose_one, Matrix.one_mul]; exact h1A i j
      · change Complex.normSq (((1 : CMatrix).conjTranspose * B) i j) = 1 / 6
        rw [Matrix.conjTranspose_one, Matrix.one_mul]; exact h1B i j
      · change Complex.normSq ((A.conjTranspose * (1 : CMatrix)) i j) = 1 / 6
        rw [ThreeSmall.cross_normSq_swap A (1 : CMatrix) i j,
          Matrix.conjTranspose_one, Matrix.one_mul]; exact h1A j i
      · exact absurd rfl hab
      · change Complex.normSq ((A.conjTranspose * B) i j) = 1 / 6
        exact hAB i j
      · change Complex.normSq ((B.conjTranspose * (1 : CMatrix)) i j) = 1 / 6
        rw [ThreeSmall.cross_normSq_swap B (1 : CMatrix) i j,
          Matrix.conjTranspose_one, Matrix.one_mul]; exact h1B j i
      · change Complex.normSq ((B.conjTranspose * A) i j) = 1 / 6
        rw [ThreeSmall.cross_normSq_swap B A i j]; exact hAB j i
      · exact absurd rfl hab
  · rintro ⟨⟨hU, hMU⟩, hv, h1v, hAv, hBv⟩
    refine ⟨hU 1, hU 2, hv, ?_, ?_, ?_, h1v, hAv, hBv⟩
    · intro i j
      have h := hMU 0 1 (by decide) i j
      change Complex.normSq (((1 : CMatrix).conjTranspose * A) i j) = 1 / 6 at h
      rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
      exact h
    · intro i j
      have h := hMU 0 2 (by decide) i j
      change Complex.normSq (((1 : CMatrix).conjTranspose * B) i j) = 1 / 6 at h
      rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
      exact h
    · intro i j
      exact hMU 1 2 (by decide) i j

-- ============================================================================
-- Section 4: l1Norm Algebra, Degree <= 8, and Height <= 376,692,271 < 10^9
-- ============================================================================

/-- Coefficient-sum norm `‖P‖₁ = ∑_m |c_m|` of an integer multivariate polynomial. -/
def l1Norm (P : Poly156) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs

private lemma l1Norm_eq_sum_of_subset {P : Poly156} {s : Finset (Fin 156 →₀ ℕ)}
    (hs : P.support ⊆ s) :
    l1Norm P = ∑ m ∈ s, (P.coeff m).natAbs := by
  rw [l1Norm]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

@[simp] theorem l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm]

@[simp] theorem l1Norm_C (a : ℤ) : l1Norm (MvPolynomial.C a) = a.natAbs := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [l1Norm, MvPolynomial.support_C, if_neg ha, Finset.sum_singleton, MvPolynomial.coeff_C,
      if_pos rfl]

@[simp] theorem l1Norm_one : l1Norm 1 = 1 := by
  simpa using l1Norm_C 1

@[simp] theorem l1Norm_X (k : Fin 156) : l1Norm (MvPolynomial.X k) = 1 := by
  rw [l1Norm, MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X_same, Int.natAbs_one]

theorem l1Norm_monomial_le (m : Fin 156 →₀ ℕ) (a : ℤ) :
    l1Norm (MvPolynomial.monomial m a) ≤ a.natAbs := by
  by_cases ha : a = 0
  · subst ha; simp
  · simp [l1Norm, MvPolynomial.support_monomial, ha]

theorem l1Norm_add_le (P Q : Poly156) : l1Norm (P + Q) ≤ l1Norm P + l1Norm Q := by
  classical
  let s := P.support ∪ Q.support
  have hPQ : (P + Q).support ⊆ s := MvPolynomial.support_add
  rw [l1Norm_eq_sum_of_subset hPQ, l1Norm_eq_sum_of_subset Finset.subset_union_left,
    l1Norm_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := rfl
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

@[simp] theorem l1Norm_neg (P : Poly156) : l1Norm (-P) = l1Norm P := by
  simp [l1Norm, MvPolynomial.support_neg, Int.natAbs_neg]

theorem l1Norm_sub_le (P Q : Poly156) : l1Norm (P - Q) ≤ l1Norm P + l1Norm Q := by
  rw [sub_eq_add_neg]
  simpa [l1Norm_neg] using l1Norm_add_le P (-Q)

theorem l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Poly156) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem l1Norm_mul_le (P Q : Poly156) : l1Norm (P * Q) ≤ l1Norm P * l1Norm Q := by
  have hP : P = ∑ m₁ ∈ P.support, MvPolynomial.monomial m₁ (P.coeff m₁) := P.as_sum
  have hQ : Q = ∑ m₂ ∈ Q.support, MvPolynomial.monomial m₂ (Q.coeff m₂) := Q.as_sum
  conv_lhs => rw [hP, hQ, Finset.sum_mul]
  refine (l1Norm_sum_le _ _).trans ?_
  calc
    ∑ m₁ ∈ P.support, l1Norm (MvPolynomial.monomial m₁ (P.coeff m₁) *
        ∑ m₂ ∈ Q.support, MvPolynomial.monomial m₂ (Q.coeff m₂))
        = ∑ m₁ ∈ P.support, l1Norm (∑ m₂ ∈ Q.support,
            MvPolynomial.monomial (m₁ + m₂) (P.coeff m₁ * Q.coeff m₂)) := by
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m₂ _ => MvPolynomial.monomial_mul_monomial
    _ ≤ ∑ m₁ ∈ P.support, ∑ m₂ ∈ Q.support,
          l1Norm (MvPolynomial.monomial (m₁ + m₂) (P.coeff m₁ * Q.coeff m₂)) :=
          Finset.sum_le_sum fun m₁ _ => l1Norm_sum_le _ _
    _ ≤ ∑ m₁ ∈ P.support, ∑ m₂ ∈ Q.support, (P.coeff m₁).natAbs * (Q.coeff m₂).natAbs := by
          refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => ?_
          simpa [Int.natAbs_mul] using l1Norm_monomial_le (m₁ + m₂) (P.coeff m₁ * Q.coeff m₂)
    _ = l1Norm P * l1Norm Q := by
          rw [l1Norm, l1Norm, Finset.sum_mul_sum]

theorem l1Norm_sq_le (P : Poly156) : l1Norm (P ^ 2) ≤ l1Norm P ^ 2 := by
  rw [sq, sq]
  exact l1Norm_mul_le P P

private lemma dotPoly_degree_and_l1 (ur ui vr vi : Coord → Poly156)
    (hur_d : ∀ k, (ur k).totalDegree ≤ 1) (hui_d : ∀ k, (ui k).totalDegree ≤ 1)
    (hvr_d : ∀ k, (vr k).totalDegree ≤ 1) (hvi_d : ∀ k, (vi k).totalDegree ≤ 1)
    (hur_n : ∀ k, l1Norm (ur k) ≤ 1) (hui_n : ∀ k, l1Norm (ui k) ≤ 1)
    (hvr_n : ∀ k, l1Norm (vr k) ≤ 1) (hvi_n : ∀ k, l1Norm (vi k) ≤ 1) :
    (dotPoly ur ui vr vi).1.totalDegree ≤ 2 ∧
    (dotPoly ur ui vr vi).2.totalDegree ≤ 2 ∧
    l1Norm (dotPoly ur ui vr vi).1 ≤ 12 ∧
    l1Norm (dotPoly ur ui vr vi).2 ≤ 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by linarith [hur_d k, hvr_d k])
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by linarith [hui_d k, hvi_d k])
  · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by linarith [hur_d k, hvi_d k])
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by linarith [hui_d k, hvr_d k])
  · refine (l1Norm_sum_le _ _).trans ?_
    calc
      ∑ k : Coord, l1Norm (ur k * vr k + ui k * vi k)
          ≤ ∑ k : Coord, (1 * 1 + 1 * 1 : ℕ) := by
            refine Finset.sum_le_sum fun k _ => (l1Norm_add_le _ _).trans (Nat.add_le_add ?_ ?_)
            · exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul (hur_n k) (hvr_n k))
            · exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul (hui_n k) (hvi_n k))
      _ = 12 := by simp
  · refine (l1Norm_sum_le _ _).trans ?_
    calc
      ∑ k : Coord, l1Norm (ur k * vi k - ui k * vr k)
          ≤ ∑ k : Coord, (1 * 1 + 1 * 1 : ℕ) := by
            refine Finset.sum_le_sum fun k _ => (l1Norm_sub_le _ _).trans (Nat.add_le_add ?_ ?_)
            · exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul (hur_n k) (hvi_n k))
            · exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul (hui_n k) (hvr_n k))
      _ = 12 := by simp

private lemma normSqDotPoly_degree_and_l1 (ur ui vr vi : Coord → Poly156)
    (hur_d : ∀ k, (ur k).totalDegree ≤ 1) (hui_d : ∀ k, (ui k).totalDegree ≤ 1)
    (hvr_d : ∀ k, (vr k).totalDegree ≤ 1) (hvi_d : ∀ k, (vi k).totalDegree ≤ 1)
    (hur_n : ∀ k, l1Norm (ur k) ≤ 1) (hui_n : ∀ k, l1Norm (ui k) ≤ 1)
    (hvr_n : ∀ k, l1Norm (vr k) ≤ 1) (hvi_n : ∀ k, l1Norm (vi k) ≤ 1) :
    (normSqDotPoly ur ui vr vi).totalDegree ≤ 4 ∧
    l1Norm (normSqDotPoly ur ui vr vi) ≤ 2 * 12 ^ 2 := by
  have hd := dotPoly_degree_and_l1 ur ui vr vi hur_d hui_d hvr_d hvi_d hur_n hui_n hvr_n hvi_n
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by linarith [hd.1])
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by linarith [hd.2.1])
  · refine (l1Norm_add_le _ _).trans ?_
    have h1 : l1Norm ((dotPoly ur ui vr vi).1 ^ 2) ≤ 12 ^ 2 :=
      (l1Norm_sq_le _).trans (Nat.pow_le_pow_left hd.2.2.1 2)
    have h2 : l1Norm ((dotPoly ur ui vr vi).2 ^ 2) ≤ 12 ^ 2 :=
      (l1Norm_sq_le _).trans (Nat.pow_le_pow_left hd.2.2.2 2)
    omega

private lemma gramErrorPoly_degree_and_l1 (cre cim : Coord → Coord → Poly156)
    (hd_re : ∀ i k, (cre i k).totalDegree ≤ 1) (hd_im : ∀ i k, (cim i k).totalDegree ≤ 1)
    (hn_re : ∀ i k, l1Norm (cre i k) ≤ 1) (hn_im : ∀ i k, l1Norm (cim i k) ≤ 1) :
    (gramErrorPoly cre cim).totalDegree ≤ 4 ∧
    l1Norm (gramErrorPoly cre cim) ≤ 36 * (13 ^ 2 + 12 ^ 2) := by
  have hterm : ∀ i j : Coord,
      ((dotPoly (cre i) (cim i) (cre j) (cim j)).1 - (if i = j then 1 else 0)) ^ 2 +
        (dotPoly (cre i) (cim i) (cre j) (cim j)).2 ^ 2 |> fun p =>
      p.totalDegree ≤ 4 ∧ l1Norm p ≤ 13 ^ 2 + 12 ^ 2 := by
    intro i j
    have hd := dotPoly_degree_and_l1 (cre i) (cim i) (cre j) (cim j)
      (hd_re i) (hd_im i) (hd_re j) (hd_im j) (hn_re i) (hn_im i) (hn_re j) (hn_im j)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
        have hsub : ((dotPoly (cre i) (cim i) (cre j) (cim j)).1 -
            (if i = j then (1 : Poly156) else 0)).totalDegree ≤ 2 := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hd.1 ?_)
          split_ifs <;> simp
        omega
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
    · refine (l1Norm_add_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (l1Norm_sq_le _).trans (Nat.pow_le_pow_left ?_ 2)
        refine (l1Norm_sub_le _ _).trans ?_
        have hite : l1Norm (if i = j then (1 : Poly156) else 0) ≤ 1 := by
          split_ifs <;> simp
        omega
      · exact (l1Norm_sq_le _).trans (Nat.pow_le_pow_left hd.2.2.2 2)
  refine ⟨?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
      MvPolynomial.totalDegree_finsetSum_le fun j _ => (hterm i j).1
  · refine (l1Norm_sum_le _ _).trans ?_
    calc
      ∑ i : Coord, l1Norm (∑ j : Coord, _)
          ≤ ∑ i : Coord, ∑ j : Coord, (13 ^ 2 + 12 ^ 2 : ℕ) :=
            Finset.sum_le_sum fun i _ => (l1Norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ => (hterm i j).2)
      _ = 36 * (13 ^ 2 + 12 ^ 2) := by simp

private lemma probPoly_degree_and_l1 (k : Fin 126) :
    (probPoly k).totalDegree ≤ 4 ∧ l1Norm (probPoly k) ≤ 2 * 12 ^ 2 := by
  have hAre_d : ∀ j r, (colARe j r).totalDegree ≤ 1 := fun j r => by simp [colARe]
  have hAim_d : ∀ j r, (colAIm j r).totalDegree ≤ 1 := fun j r => by simp [colAIm]
  have hBre_d : ∀ j r, (colBRe j r).totalDegree ≤ 1 := fun j r => by simp [colBRe]
  have hBim_d : ∀ j r, (colBIm j r).totalDegree ≤ 1 := fun j r => by simp [colBIm]
  have hVre_d : ∀ r, (vecVRe r).totalDegree ≤ 1 := fun r => by simp [vecVRe]
  have hVim_d : ∀ r, (vecVIm r).totalDegree ≤ 1 := fun r => by simp [vecVIm]
  have hAre_n : ∀ j r, l1Norm (colARe j r) ≤ 1 := fun j r => by simp [colARe]
  have hAim_n : ∀ j r, l1Norm (colAIm j r) ≤ 1 := fun j r => by simp [colAIm]
  have hBre_n : ∀ j r, l1Norm (colBRe j r) ≤ 1 := fun j r => by simp [colBRe]
  have hBim_n : ∀ j r, l1Norm (colBIm j r) ≤ 1 := fun j r => by simp [colBIm]
  have hVre_n : ∀ r, l1Norm (vecVRe r) ≤ 1 := fun r => by simp [vecVRe]
  have hVim_n : ∀ r, l1Norm (vecVIm r) ≤ 1 := fun r => by simp [vecVIm]
  have hAre_sq : ∀ j r, l1Norm (colARe j r ^ 2) ≤ 1 := fun j r => by
    simpa [colARe] using l1Norm_sq_le (colARe j r)
  have hAim_sq : ∀ j r, l1Norm (colAIm j r ^ 2) ≤ 1 := fun j r => by
    simpa [colAIm] using l1Norm_sq_le (colAIm j r)
  have hBre_sq : ∀ j r, l1Norm (colBRe j r ^ 2) ≤ 1 := fun j r => by
    simpa [colBRe] using l1Norm_sq_le (colBRe j r)
  have hBim_sq : ∀ j r, l1Norm (colBIm j r ^ 2) ≤ 1 := fun j r => by
    simpa [colBIm] using l1Norm_sq_le (colBIm j r)
  have hVre_sq : ∀ r, l1Norm (vecVRe r ^ 2) ≤ 1 := fun r => by
    simpa [vecVRe] using l1Norm_sq_le (vecVRe r)
  have hVim_sq : ∀ r, l1Norm (vecVIm r ^ 2) ≤ 1 := fun r => by
    simpa [vecVIm] using l1Norm_sq_le (vecVIm r)
  unfold probPoly
  split_ifs
  · constructor
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [colARe])
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [colAIm])
    · refine (l1Norm_add_le _ _).trans ?_
      have h1 := hAre_sq ⟨k.val % 6, by omega⟩ ⟨k.val / 6, by omega⟩
      have h2 := hAim_sq ⟨k.val % 6, by omega⟩ ⟨k.val / 6, by omega⟩
      omega
  · constructor
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [colBRe])
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [colBIm])
    · refine (l1Norm_add_le _ _).trans ?_
      have h1 := hBre_sq ⟨(k.val - 36) % 6, by omega⟩ ⟨(k.val - 36) / 6, by omega⟩
      have h2 := hBim_sq ⟨(k.val - 36) % 6, by omega⟩ ⟨(k.val - 36) / 6, by omega⟩
      omega
  · exact normSqDotPoly_degree_and_l1 _ _ _ _ (hAre_d _) (hAim_d _) (hBre_d _) (hBim_d _)
      (hAre_n _) (hAim_n _) (hBre_n _) (hBim_n _)
  · constructor
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [vecVRe])
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [vecVIm])
    · refine (l1Norm_add_le _ _).trans ?_
      have h1 := hVre_sq ⟨k.val - 108, by omega⟩
      have h2 := hVim_sq ⟨k.val - 108, by omega⟩
      omega
  · exact normSqDotPoly_degree_and_l1 _ _ _ _ (hAre_d _) (hAim_d _) hVre_d hVim_d
      (hAre_n _) (hAim_n _) hVre_n hVim_n
  · exact normSqDotPoly_degree_and_l1 _ _ _ _ (hBre_d _) (hBim_d _) hVre_d hVim_d
      (hBre_n _) (hBim_n _) hVre_n hVim_n

private lemma vecNormSqPoly_degree_and_l1 :
    vecNormSqPoly.totalDegree ≤ 2 ∧ l1Norm vecNormSqPoly ≤ 12 := by
  constructor
  · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [vecVRe])
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [vecVIm])
  · refine (l1Norm_sum_le _ _).trans ?_
    calc
      ∑ k : Coord, l1Norm (vecVRe k ^ 2 + vecVIm k ^ 2)
          ≤ ∑ k : Coord, (1 + 1 : ℕ) := by
            refine Finset.sum_le_sum fun k _ => (l1Norm_add_le _ _).trans (Nat.add_le_add ?_ ?_)
            · simpa [vecVRe] using l1Norm_sq_le (vecVRe k)
            · simpa [vecVIm] using l1Norm_sq_le (vecVIm k)
      _ = 12 := by simp

theorem q6ResidualPoly_totalDegree_le : q6ResidualPoly.totalDegree ≤ 8 := by
  have hA := (gramErrorPoly_degree_and_l1 colARe colAIm (fun j r => by simp [colARe])
    (fun j r => by simp [colAIm]) (fun j r => by simp [colARe]) (fun j r => by simp [colAIm])).1
  have hB := (gramErrorPoly_degree_and_l1 colBRe colBIm (fun j r => by simp [colBRe])
    (fun j r => by simp [colBIm]) (fun j r => by simp [colBRe]) (fun j r => by simp [colBIm])).1
  have hV : ((vecNormSqPoly - 1) ^ 2).totalDegree ≤ 4 := by
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hv := vecNormSqPoly_degree_and_l1.1
    have hsub : (vecNormSqPoly - 1).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le hv (by simp))
    omega
  have hP : (∑ k : Fin 126, (6 * probPoly k - 1) ^ 2).totalDegree ≤ 8 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hpk := (probPoly_degree_and_l1 k).1
    have hmul : ((6 : Poly156) * probPoly k).totalDegree ≤ 4 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h6 : (6 : Poly156).totalDegree = 0 := MvPolynomial.totalDegree_C (6 : ℤ)
      omega
    have hsub : (6 * probPoly k - 1).totalDegree ≤ 4 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le hmul (by simp))
    omega
  unfold q6ResidualPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hP)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hV.trans (by omega)))
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hA.trans (by omega)) (hB.trans (by omega)))

theorem q6ResidualPoly_l1Norm_le : l1Norm q6ResidualPoly ≤ 376692271 := by
  have hA := (gramErrorPoly_degree_and_l1 colARe colAIm (fun j r => by simp [colARe])
    (fun j r => by simp [colAIm]) (fun j r => by simp [colARe]) (fun j r => by simp [colAIm])).2
  have hB := (gramErrorPoly_degree_and_l1 colBRe colBIm (fun j r => by simp [colBRe])
    (fun j r => by simp [colBIm]) (fun j r => by simp [colBRe]) (fun j r => by simp [colBIm])).2
  have hV : l1Norm ((vecNormSqPoly - 1) ^ 2) ≤ 13 ^ 2 := by
    refine (l1Norm_sq_le _).trans (Nat.pow_le_pow_left ?_ 2)
    have hv := vecNormSqPoly_degree_and_l1.2
    have hsub := l1Norm_sub_le vecNormSqPoly 1
    simp only [l1Norm_one] at hsub
    omega
  have hP : l1Norm (∑ k : Fin 126, (6 * probPoly k - 1) ^ 2) ≤
      126 * (6 * 2 * 12 ^ 2 + 1) ^ 2 := by
    refine (l1Norm_sum_le _ _).trans ?_
    calc
      ∑ k : Fin 126, l1Norm ((6 * probPoly k - 1) ^ 2)
          ≤ ∑ k : Fin 126, (6 * 2 * 12 ^ 2 + 1) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => (l1Norm_sq_le _).trans (Nat.pow_le_pow_left ?_ 2)
            refine (l1Norm_sub_le _ _).trans ?_
            have h6 : l1Norm ((6 : Poly156) * probPoly k) ≤ 6 * (2 * 12 ^ 2) := by
              refine (l1Norm_mul_le _ _).trans ?_
              have hc : l1Norm (6 : Poly156) = 6 := by
                change l1Norm (MvPolynomial.C (6 : ℤ)) = 6
                rw [l1Norm_C]; decide
              rw [hc]
              exact Nat.mul_le_mul_left 6 (probPoly_degree_and_l1 k).2
            simp only [l1Norm_one]
            omega
      _ = 126 * (6 * 2 * 12 ^ 2 + 1) ^ 2 := by simp
  have hSum :
      36 * (13 ^ 2 + 12 ^ 2) + 36 * (13 ^ 2 + 12 ^ 2) + 13 ^ 2 +
        126 * (6 * 2 * 12 ^ 2 + 1) ^ 2 = 376692271 := by decide
  unfold q6ResidualPoly
  have h1 := l1Norm_add_le (gramErrorPoly colARe colAIm + gramErrorPoly colBRe colBIm +
    (vecNormSqPoly - 1) ^ 2) (∑ k : Fin 126, (6 * probPoly k - 1) ^ 2)
  have h2 := l1Norm_add_le (gramErrorPoly colARe colAIm + gramErrorPoly colBRe colBIm)
    ((vecNormSqPoly - 1) ^ 2)
  have h3 := l1Norm_add_le (gramErrorPoly colARe colAIm) (gramErrorPoly colBRe colBIm)
  omega

theorem q6ResidualPoly_l1Norm_lt : l1Norm q6ResidualPoly < 10 ^ 9 := by
  have h := q6ResidualPoly_l1Norm_le
  omega

end

end MUB
