import MUB.ApproxTripleFloor
import MUB.Model
import MUB.AgreementMargin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# MUB.ApproxTripleFloorBridge (`COUNTER-APPROX-TRIPLE-FLOOR`)

Lifts the core-verified (`v4.33.0`, kernel `rfl`/`decide`) exact ring computation in
`MUB.ApproxTripleFloor` into `MUBN6Full.CMatrix` / `MUBN6Full.Space` (`v4.36.0`) via
the `*-ring` homomorphism `Z12Sqrt2Sqrt5.toComplex : Z12Sqrt2Sqrt5 → ℂ`:
1. `rMat`, `hMat`, `kMat` (`MUBN6Full.CMatrix`) are orthonormal unitaries.
2. All 108 internal cross overlaps of `(rMat, hMat, kMat)` satisfy
   `|p - 1/6| ≤ 14/591 < 1/40`, with exact equality `14/591` at `(rMat 2, hMat 0)`.
3. Witness state `vVec : Coord → ℂ` has `∑ i, normSq (vVec i) = 1`, exact collision
   sums `[55964329/326189645, 129563/756450, 211157/1260750]`, and mean cost
   `C_T(vVec) = 37454688212/220178010375 < 409/2400 = 1/6 + 6 * (1/40)^2`,
   refuting any uniform collision floor `L > 409/2400` on triples in the `1/40` band.
4. `r1_v_discrepancy_gt_one_fortieth`: `p_{0,1}(vVec) = 29/205`, so
   `|29/205 - 1/6| = 31/1230 > 1/40`.

All theorems use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MUB

open scoped BigOperators ComplexConjugate
open MUBN6Full
open MUB.ApproxTripleFloor

noncomputable section

-- ============================================================================
-- Section 1: Ring Homomorphism Z12 -> ℂ and Z12Sqrt2Sqrt5 -> ℂ
-- ============================================================================

def z12ToComplex (x : Z12) : ℂ :=
  (x.a0 : ℂ) + (x.a1 : ℂ) * Complex.I + (x.a2 : ℂ) * omega +
    (x.a3 : ℂ) * Complex.I * omega

private lemma omega_sq_eq : omega ^ 2 = -1 - omega := by
  linear_combination omega_sum

@[simp] lemma z12ToComplex_zero : z12ToComplex Z12.zero = 0 := by
  simp [z12ToComplex, Z12.zero]

@[simp] lemma z12ToComplex_one : z12ToComplex Z12.one = 1 := by
  simp [z12ToComplex, Z12.one]

@[simp] lemma z12ToComplex_ofInt (n : Int) : z12ToComplex (Z12.ofInt n) = (n : ℂ) := by
  simp [z12ToComplex, Z12.ofInt]

@[simp] lemma z12ToComplex_add (x y : Z12) :
    z12ToComplex (Z12.add x y) = z12ToComplex x + z12ToComplex y := by
  simp [z12ToComplex, Z12.add_eq]
  ring

@[simp] lemma z12ToComplex_sub (x y : Z12) :
    z12ToComplex (Z12.sub x y) = z12ToComplex x - z12ToComplex y := by
  simp [z12ToComplex, Z12.sub]
  ring

@[simp] lemma z12ToComplex_neg (x : Z12) :
    z12ToComplex (Z12.neg x) = -z12ToComplex x := by
  simp [z12ToComplex, Z12.neg]
  ring

@[simp] lemma z12ToComplex_scale (k : Int) (x : Z12) :
    z12ToComplex (Z12.scale k x) = (k : ℂ) * z12ToComplex x := by
  simp [z12ToComplex, Z12.scale_eq]
  ring

@[simp] lemma z12ToComplex_mul (x y : Z12) :
    z12ToComplex (Z12.mul x y) = z12ToComplex x * z12ToComplex y := by
  simp only [z12ToComplex, Z12.mul_eq]
  push_cast
  ring_nf
  rw [Complex.I_sq, omega_sq_eq]
  ring_nf

@[simp] lemma z12ToComplex_conj (x : Z12) :
    z12ToComplex (Z12.conj x) = star (z12ToComplex x) := by
  simp only [z12ToComplex, Z12.conj_eq, Complex.star_def, map_add, map_mul, map_intCast,
    Complex.conj_I, omega_conj, omega_sq_eq]
  push_cast
  ring

def z12sToComplex (x : Z12Sqrt2Sqrt5) : ℂ :=
  z12ToComplex x.c0 +
  z12ToComplex x.c1 * (Real.sqrt 2 : ℂ) +
  z12ToComplex x.c2 * (Real.sqrt 5 : ℂ) +
  z12ToComplex x.c3 * (Real.sqrt 2 : ℂ) * (Real.sqrt 5 : ℂ)

private lemma sqrt2_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

private lemma sqrt5_sq_c : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

@[simp] lemma z12sToComplex_zero : z12sToComplex Z12Sqrt2Sqrt5.zero = 0 := by
  simp [z12sToComplex, Z12Sqrt2Sqrt5.zero]

@[simp] lemma z12sToComplex_ofZ12 (c : Z12) :
    z12sToComplex (Z12Sqrt2Sqrt5.ofZ12 c) = z12ToComplex c := by
  simp [z12sToComplex, Z12Sqrt2Sqrt5.ofZ12]

@[simp] lemma z12sToComplex_ofInt (n : Int) :
    z12sToComplex (Z12Sqrt2Sqrt5.ofInt n) = (n : ℂ) := by
  simp [Z12Sqrt2Sqrt5.ofInt]

@[simp] lemma z12sToComplex_add (x y : Z12Sqrt2Sqrt5) :
    z12sToComplex (Z12Sqrt2Sqrt5.add x y) = z12sToComplex x + z12sToComplex y := by
  simp [z12sToComplex, Z12Sqrt2Sqrt5.add_eq]
  ring

@[simp] lemma z12sToComplex_sub (x y : Z12Sqrt2Sqrt5) :
    z12sToComplex (Z12Sqrt2Sqrt5.sub x y) = z12sToComplex x - z12sToComplex y := by
  simp [z12sToComplex, Z12Sqrt2Sqrt5.sub]
  ring

@[simp] lemma z12sToComplex_neg (x : Z12Sqrt2Sqrt5) :
    z12sToComplex (Z12Sqrt2Sqrt5.neg x) = -z12sToComplex x := by
  simp [z12sToComplex, Z12Sqrt2Sqrt5.neg]
  ring

@[simp] lemma z12sToComplex_scale (k : Int) (x : Z12Sqrt2Sqrt5) :
    z12sToComplex (Z12Sqrt2Sqrt5.scale k x) = (k : ℂ) * z12sToComplex x := by
  simp [z12sToComplex, Z12Sqrt2Sqrt5.scale]
  ring

@[simp] lemma z12sToComplex_mul (x y : Z12Sqrt2Sqrt5) :
    z12sToComplex (Z12Sqrt2Sqrt5.mul x y) = z12sToComplex x * z12sToComplex y := by
  simp only [z12sToComplex, Z12Sqrt2Sqrt5.mul_eq, z12ToComplex_add, z12ToComplex_scale,
    z12ToComplex_mul]
  push_cast
  ring_nf
  rw [sqrt2_sq_c, sqrt5_sq_c]
  ring_nf

@[simp] lemma z12sToComplex_conj (x : Z12Sqrt2Sqrt5) :
    z12sToComplex (Z12Sqrt2Sqrt5.conj x) = star (z12sToComplex x) := by
  simp only [z12sToComplex, Z12Sqrt2Sqrt5.conj_eq, star_add, star_mul', z12ToComplex_conj]
  have hs2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
  have hs5 : star (Real.sqrt 5 : ℂ) = (Real.sqrt 5 : ℂ) := by simp
  rw [hs2, hs5]

@[simp] lemma z12sToComplex_absSq (x : Z12Sqrt2Sqrt5) :
    z12sToComplex (Z12Sqrt2Sqrt5.absSq x) = (Complex.normSq (z12sToComplex x) : ℂ) := by
  rw [Z12Sqrt2Sqrt5.absSq, z12sToComplex_mul, z12sToComplex_conj, mul_comm, Complex.star_def,
    Complex.mul_conj]

lemma z12sToComplex_sum6 (f : Coord → Z12Sqrt2Sqrt5) :
    z12sToComplex (sum6 f) = ∑ i : Coord, z12sToComplex (f i) := by
  simp [sum6, Fin.sum_univ_six]
  ring

lemma z12sToComplex_dot (a b : Ray) :
    z12sToComplex (dot a b) =
      ∑ i : Coord, star (z12sToComplex (a.num i)) * z12sToComplex (b.num i) := by
  simp [dot, z12sToComplex_sum6]

-- ============================================================================
-- Section 2: Lifted Complex Matrices (R, H, K) and Witness Vector v
-- ============================================================================

def rayToVec (r : Ray) : Coord → ℂ :=
  fun i => ((Real.sqrt (r.normSq : ℝ) : ℝ) : ℂ)⁻¹ * z12sToComplex (r.num i)

def basisOfRays (B : Fin 6 → Ray) : CMatrix :=
  fun i j => rayToVec (B j) i

def rMat : CMatrix := basisOfRays rotatedBasis
def hMat : CMatrix := basisOfRays hBasis
def kMat : CMatrix := basisOfRays kBasis
def vVec : Coord → ℂ := rayToVec witnessV

private lemma rayToVec_inner (a b : Ray) (ha : 0 < a.normSq) (hb : 0 < b.normSq) :
    ∑ i : Coord, star (rayToVec a i) * rayToVec b i =
      (((Real.sqrt (a.normSq : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (b.normSq : ℝ) : ℝ) : ℂ)⁻¹) *
        z12sToComplex (dot a b) := by
  rw [z12sToComplex_dot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsa : star (((Real.sqrt (a.normSq : ℝ) : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (a.normSq : ℝ) : ℝ) : ℂ)⁻¹ := by simp
  simp only [rayToVec, star_mul', hsa]
  ring

private lemma rayToVec_normSq_inner (a b : Ray) (ha : 0 < a.normSq) (hb : 0 < b.normSq) :
    Complex.normSq (∑ i : Coord, star (rayToVec a i) * rayToVec b i) =
      (Complex.normSq (z12sToComplex (dot a b))) / ((a.normSq : ℝ) * (b.normSq : ℝ)) := by
  rw [rayToVec_inner a b ha hb, Complex.normSq_mul, Complex.normSq_mul]
  have haR : (0 : ℝ) ≤ (a.normSq : ℝ) := by exact_mod_cast ha.le
  have hbR : (0 : ℝ) ≤ (b.normSq : ℝ) := by exact_mod_cast hb.le
  have hsa : Complex.normSq (((Real.sqrt (a.normSq : ℝ) : ℝ) : ℂ)⁻¹) = (a.normSq : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, ← sq, Real.sq_sqrt haR]
  have hsb : Complex.normSq (((Real.sqrt (b.normSq : ℝ) : ℝ) : ℂ)⁻¹) = (b.normSq : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hbR]
  rw [hsa, hsb]
  ring

private lemma basis_unitary_of_dot (B : Fin 6 → Ray)
    (hpos : ∀ j : Fin 6, 0 < (B j).normSq)
    (hdot : ∀ i j : Fin 6, dot (B i) (B j) =
      if i = j then Z12Sqrt2Sqrt5.ofInt (B i).normSq else Z12Sqrt2Sqrt5.zero) :
    (basisOfRays B).conjTranspose * basisOfRays B = 1 := by
  ext i j
  have h1 : ((basisOfRays B).conjTranspose * basisOfRays B) i j =
      ∑ k : Coord, star (rayToVec (B i) k) * rayToVec (B j) k := by
    simp [basisOfRays, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h1, rayToVec_inner (B i) (B j) (hpos i) (hpos j), hdot i j]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, z12sToComplex_ofInt, Matrix.one_apply_eq]
    have hsq : (((Real.sqrt ((B i).normSq : ℝ) : ℝ) : ℂ)) ^ 2 = ((B i).normSq : ℂ) := by
      have haR : (0 : ℝ) ≤ ((B i).normSq : ℝ) := by exact_mod_cast (hpos i).le
      exact_mod_cast Real.sq_sqrt haR
    have hne : (((Real.sqrt ((B i).normSq : ℝ) : ℝ) : ℂ)) ≠ 0 := by
      have hposR : (0 : ℝ) < Real.sqrt ((B i).normSq : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast hpos i)
      exact_mod_cast hposR.ne'
    calc
      (((Real.sqrt ((B i).normSq : ℝ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ((B i).normSq : ℝ) : ℝ) : ℂ)⁻¹) * ((B i).normSq : ℂ)
          = ((((Real.sqrt ((B i).normSq : ℝ) : ℝ) : ℂ)) ^ 2)⁻¹ * ((B i).normSq : ℂ) := by
              rw [← mul_inv, ← sq]
      _ = ((B i).normSq : ℂ)⁻¹ * ((B i).normSq : ℂ) := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ (by rw [← hsq]; exact pow_ne_zero 2 hne)
  · simp [hij, Matrix.one_apply]

theorem rMat_unitary : rMat.conjTranspose * rMat = 1 :=
  basis_unitary_of_dot rotatedBasis (fun j => by fin_cases j <;> decide) triple_orthonormal.2.1

theorem hMat_unitary : hMat.conjTranspose * hMat = 1 :=
  basis_unitary_of_dot hBasis (fun j => by fin_cases j <;> decide) triple_orthonormal.2.2.1

theorem kMat_unitary : kMat.conjTranspose * kMat = 1 :=
  basis_unitary_of_dot kBasis (fun j => by fin_cases j <;> decide) triple_orthonormal.2.2.2.1

theorem vVec_normSq_eq_one : ∑ i : Coord, Complex.normSq (vVec i) = 1 := by
  have hvdot : z12sToComplex (dot witnessV witnessV) = (205 : ℂ) := by
    rw [triple_orthonormal.2.2.2.2, z12sToComplex_ofInt]; rfl
  have h1 : ∑ i : Coord, star (vVec i) * vVec i = 1 := by
    change ∑ i : Coord, star (rayToVec witnessV i) * rayToVec witnessV i = 1
    rw [rayToVec_inner witnessV witnessV (by decide) (by decide), hvdot]
    have hsq : (((Real.sqrt ((witnessV.normSq : ℝ)) : ℝ) : ℂ)) ^ 2 = (205 : ℂ) := by
      have h205 : witnessV.normSq = 205 := rfl
      rw [h205]
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 205)
    have hne : (((Real.sqrt (witnessV.normSq : ℝ) : ℝ) : ℂ)) ≠ 0 := by
      have hposR : (0 : ℝ) < Real.sqrt 205 := Real.sqrt_pos.mpr (by norm_num)
      have h205 : witnessV.normSq = 205 := rfl
      rw [h205]
      exact_mod_cast hposR.ne'
    calc
      _ = ((((Real.sqrt (witnessV.normSq : ℝ) : ℝ) : ℂ)) ^ 2)⁻¹ * (205 : ℂ) := by
            rw [← mul_inv, ← sq]
      _ = (205 : ℂ)⁻¹ * (205 : ℂ) := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ (by norm_num)
  apply Complex.ofReal_injective
  push_cast
  calc
    ∑ i : Coord, (Complex.normSq (vVec i) : ℂ)
        = ∑ i : Coord, star (vVec i) * vVec i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
    _ = 1 := h1

-- ============================================================================
-- Section 3: Discrepancy Bound 14/591 < 1/40, Collision Mean < 409/2400, R1 Gap
-- ============================================================================

private lemma discrepancy_le_of_pairCheck {a b : Ray} (ha : 0 < a.normSq) (hb : 0 < b.normSq)
    (h : pairDiscrepancyLe14_591 a b = true) :
    |Complex.normSq (∑ i : Coord, star (rayToVec a i) * rayToVec b i) - (1 : ℝ) / 6| ≤
      (14 : ℝ) / 591 := by
  obtain ⟨m, hmEq, hmNonneg, hmLe⟩ := pairDiscrepancyLe14_591_spec h
  let den : ℝ := (a.normSq : ℝ) * (b.normSq : ℝ)
  have hden_pos : 0 < den := by
    have hposZ : (0 : ℤ) < a.normSq * b.normSq := mul_pos ha hb
    have hposR : (0 : ℝ) < ((a.normSq * b.normSq : ℤ) : ℝ) := by exact_mod_cast hposZ
    simpa [den] using hposR
  have hp : Complex.normSq (∑ i : Coord, star (rayToVec a i) * rayToVec b i) =
      (Complex.normSq (z12sToComplex (dot a b))) / den :=
    rayToVec_normSq_inner a b ha hb
  have hcEq : z12sToComplex (Z12Sqrt2Sqrt5.mul
      (Z12Sqrt2Sqrt5.sub (Z12Sqrt2Sqrt5.scale 6 (Z12Sqrt2Sqrt5.absSq (dot a b)))
        (Z12Sqrt2Sqrt5.ofInt (a.normSq * b.normSq)))
      (Z12Sqrt2Sqrt5.sub (Z12Sqrt2Sqrt5.scale 6 (Z12Sqrt2Sqrt5.absSq (dot a b)))
        (Z12Sqrt2Sqrt5.ofInt (a.normSq * b.normSq)))) = (m : ℂ) := by
    rw [hmEq, z12sToComplex_ofInt]
  simp only [z12sToComplex_mul, z12sToComplex_sub, z12sToComplex_scale,
    z12sToComplex_absSq, z12sToComplex_ofInt] at hcEq
  have hdenC : ((a.normSq * b.normSq : ℤ) : ℂ) = (den : ℂ) := by
    dsimp [den]; push_cast; rfl
  rw [hdenC] at hcEq
  have hR_eq : (6 * Complex.normSq (z12sToComplex (dot a b)) - den) ^ 2 = (m : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination hcEq
  have hmLeR : (m : ℝ) * 591 ^ 2 ≤ 14 ^ 2 * 36 * den ^ 2 := by
    have h1 : m * 349281 ≤ 7056 * (a.normSq * b.normSq) * (a.normSq * b.normSq) := hmLe
    have h2 : ((m * 349281 : Int) : ℝ) ≤
        ((7056 * (a.normSq * b.normSq) * (a.normSq * b.normSq) : Int) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    nlinarith [show den = (a.normSq : ℝ) * (b.normSq : ℝ) from rfl]
  have hsq_le : (Complex.normSq (z12sToComplex (dot a b)) / den - (1 : ℝ) / 6) ^ 2 ≤
      ((14 : ℝ) / 591) ^ 2 := by
    have h1 : (Complex.normSq (z12sToComplex (dot a b)) / den - (1 : ℝ) / 6) ^ 2 =
        (m : ℝ) / (36 * den ^ 2) := by
      field_simp [hden_pos.ne']
      linarith [hR_eq]
    rw [h1, div_le_iff₀ (by positivity)]
    nlinarith
  rw [hp]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by norm_num))

theorem r_h_k_internal_discrepancy_le_14_591 :
    let T : Fin 3 → CMatrix := ![rMat, hMat, kMat]
    ∀ r s : Fin 3, r ≠ s → ∀ i j : Coord,
      |Complex.normSq (((T r).conjTranspose * T s) i j) - (1 : ℝ) / 6| ≤ (14 : ℝ) / 591 := by
  intro T r s hrs i j
  have hRpos : ∀ c : Coord, 0 < (rotatedBasis c).normSq := fun c => by fin_cases c <;> decide
  have hHpos : ∀ c : Coord, 0 < (hBasis c).normSq := fun c => by fin_cases c <;> decide
  have hKpos : ∀ c : Coord, 0 < (kBasis c).normSq := fun c => by fin_cases c <;> decide
  have hRH : ∀ a b : Coord,
      |Complex.normSq ((rMat.conjTranspose * hMat) a b) - (1 : ℝ) / 6| ≤ (14 : ℝ) / 591 := by
    intro a b
    simpa [rMat, hMat, basisOfRays, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      discrepancy_le_of_pairCheck (hRpos a) (hHpos b)
        (basisPairDiscrepancyLe14_591_sound _ _ r_h_discrepancy_le a b)
  have hRK : ∀ a b : Coord,
      |Complex.normSq ((rMat.conjTranspose * kMat) a b) - (1 : ℝ) / 6| ≤ (14 : ℝ) / 591 := by
    intro a b
    simpa [rMat, kMat, basisOfRays, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      discrepancy_le_of_pairCheck (hRpos a) (hKpos b)
        (basisPairDiscrepancyLe14_591_sound _ _ r_k_discrepancy_le a b)
  have hHK : ∀ a b : Coord,
      |Complex.normSq ((hMat.conjTranspose * kMat) a b) - (1 : ℝ) / 6| ≤ (14 : ℝ) / 591 := by
    intro a b
    simpa [hMat, kMat, basisOfRays, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      discrepancy_le_of_pairCheck (hHpos a) (hKpos b)
        (basisPairDiscrepancyLe14_591_sound _ _ h_k_discrepancy_le a b)
  fin_cases r <;> fin_cases s
  · exact (hrs rfl).elim
  · exact hRH i j
  · exact hRK i j
  · rw [ThreeSmall.cross_normSq_swap]; exact hRH j i
  · exact (hrs rfl).elim
  · exact hHK i j
  · rw [ThreeSmall.cross_normSq_swap]; exact hRK j i
  · rw [ThreeSmall.cross_normSq_swap]; exact hHK j i
  · exact (hrs rfl).elim

private lemma clearedCollisionSum_real (B : Fin 6 → Ray) (lcmDen : Int) (hlcm : 0 < lcmDen)
    (hBpos : ∀ j : Coord, 0 < (B j).normSq)
    (hdiv : ∀ j : Coord, ((B j).normSq * witnessV.normSq) ∣ lcmDen)
    {sumInt : Int} (hSum : clearedCollisionSum B lcmDen = Z12Sqrt2Sqrt5.ofInt sumInt) :
    ∑ j : Coord, (Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i)) ^ 2 =
      (sumInt : ℝ) / ((lcmDen : ℝ) ^ 2) := by
  have hcEq : z12sToComplex (clearedCollisionSum B lcmDen) = (sumInt : ℂ) := by
    rw [hSum, z12sToComplex_ofInt]
  have hdivR : ∀ j : Coord,
      (((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ)) *
        (((B j).normSq : ℝ) * (witnessV.normSq : ℝ)) = (lcmDen : ℝ) := by
    intro j
    have hd := Int.mul_ediv_cancel' (hdiv j)
    have h1 : ((((B j).normSq * witnessV.normSq) *
        (lcmDen / ((B j).normSq * witnessV.normSq)) : Int) : ℝ) = (lcmDen : ℝ) := by
      exact_mod_cast hd
    push_cast at h1
    linarith
  have hsum_c : z12sToComplex (clearedCollisionSum B lcmDen) =
      ∑ j : Coord, ((lcmDen : ℂ) ^ 2) *
        ((Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i) : ℂ) ^ 2) := by
    simp only [clearedCollisionSum, z12sToComplex_sum6]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z12sToComplex_scale, z12sToComplex_mul, z12sToComplex_absSq]
    have hp : Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i) =
        Complex.normSq (z12sToComplex (dot (B j) witnessV)) /
          (((B j).normSq : ℝ) * (witnessV.normSq : ℝ)) :=
      rayToVec_normSq_inner (B j) witnessV (hBpos j) (by decide)
    have hmul : ((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ) *
        Complex.normSq (z12sToComplex (dot (B j) witnessV)) =
        (lcmDen : ℝ) * Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i) := by
      rw [hp, mul_div_assoc', eq_div_iff (by
        exact_mod_cast (mul_pos (hBpos j) (by decide : (0 : Int) < witnessV.normSq)).ne')]
      calc
        ((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ) *
            Complex.normSq (z12sToComplex (dot (B j) witnessV)) *
            (((B j).normSq : ℝ) * (witnessV.normSq : ℝ))
            = (((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ) *
                (((B j).normSq : ℝ) * (witnessV.normSq : ℝ))) *
                Complex.normSq (z12sToComplex (dot (B j) witnessV)) := by ring
        _ = (lcmDen : ℝ) * Complex.normSq (z12sToComplex (dot (B j) witnessV)) := by
              rw [hdivR j]
    have hmul_sq : (((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ) *
        ((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ)) *
        (Complex.normSq (z12sToComplex (dot (B j) witnessV)) *
          Complex.normSq (z12sToComplex (dot (B j) witnessV))) =
        (lcmDen : ℝ) ^ 2 *
          (Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i)) ^ 2 := by
      calc
        (((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ) *
            ((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ)) *
            (Complex.normSq (z12sToComplex (dot (B j) witnessV)) *
              Complex.normSq (z12sToComplex (dot (B j) witnessV)))
            = (((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ) *
                Complex.normSq (z12sToComplex (dot (B j) witnessV))) *
              (((lcmDen / ((B j).normSq * witnessV.normSq) : Int) : ℝ) *
                Complex.normSq (z12sToComplex (dot (B j) witnessV))) := by ring
        _ = ((lcmDen : ℝ) * Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i)) *
              ((lcmDen : ℝ) * Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i)) := by
            rw [hmul]
        _ = (lcmDen : ℝ) ^ 2 *
              (Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i)) ^ 2 := by ring
    exact_mod_cast hmul_sq
  have hsumR : (lcmDen : ℝ) ^ 2 *
      ∑ j : Coord, (Complex.normSq (∑ i : Coord, star (rayToVec (B j) i) * vVec i)) ^ 2 =
      (sumInt : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    rw [Finset.mul_sum]
    rw [← hsum_c, hcEq]
  have hlcm_ne : (lcmDen : ℝ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < (lcmDen : ℝ) := by exact_mod_cast hlcm
    positivity
  exact (eq_div_iff hlcm_ne).mpr (by linarith)

theorem vVec_collision_mean_lt_409_2400 :
    let cR := ∑ j : Coord, (Complex.normSq (∑ i : Coord, star (rMat i j) * vVec i)) ^ 2
    let cH := ∑ j : Coord, (Complex.normSq (∑ i : Coord, star (hMat i j) * vVec i)) ^ 2
    let cK := ∑ j : Coord, (Complex.normSq (∑ i : Coord, star (kMat i j) * vVec i)) ^ 2
    cR = (55964329 : ℝ) / 326189645 ∧
    cH = (129563 : ℝ) / 756450 ∧
    cK = (211157 : ℝ) / 1260750 ∧
    (cR + cH + cK) / 3 = (37454688212 : ℝ) / 220178010375 ∧
    (cR + cH + cK) / 3 < (409 : ℝ) / 2400 := by
  have hR := clearedCollisionSum_real rotatedBasis 40385 (by decide)
    (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide)
    v_collision_sums_exact.1
  have hH := clearedCollisionSum_real hBasis 1230 (by decide)
    (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide)
    v_collision_sums_exact.2.2.1
  have hK := clearedCollisionSum_real kBasis 61500 (by decide)
    (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide)
    v_collision_sums_exact.2.2.2.2.1
  have hR' : (279821645 : ℝ) / (40385 : ℝ) ^ 2 = (55964329 : ℝ) / 326189645 := by norm_num
  have hH' : (259126 : ℝ) / (1230 : ℝ) ^ 2 = (129563 : ℝ) / 756450 := by norm_num
  have hK' : (633471000 : ℝ) / (61500 : ℝ) ^ 2 = (211157 : ℝ) / 1260750 := by norm_num
  dsimp only
  have hcR : ∑ j : Coord, (Complex.normSq (∑ i : Coord, star (rMat i j) * vVec i)) ^ 2 =
      (55964329 : ℝ) / 326189645 := by
    simpa [rMat, basisOfRays, rayToVec] using hR.trans hR'
  have hcH : ∑ j : Coord, (Complex.normSq (∑ i : Coord, star (hMat i j) * vVec i)) ^ 2 =
      (129563 : ℝ) / 756450 := by
    simpa [hMat, basisOfRays, rayToVec] using hH.trans hH'
  have hcK : ∑ j : Coord, (Complex.normSq (∑ i : Coord, star (kMat i j) * vVec i)) ^ 2 =
      (211157 : ℝ) / 1260750 := by
    simpa [kMat, basisOfRays, rayToVec] using hK.trans hK'
  refine ⟨hcR, hcH, hcK, ?_, ?_⟩ <;> rw [hcR, hcH, hcK] <;> norm_num

theorem r1_vVec_discrepancy_gt_one_fortieth :
    Complex.normSq (∑ i : Coord, star (rMat i 1) * vVec i) = (29 : ℝ) / 205 ∧
    |Complex.normSq (∑ i : Coord, star (rMat i 1) * vVec i) - (1 : ℝ) / 6| = (31 : ℝ) / 1230 ∧
    (1 : ℝ) / 40 < |Complex.normSq (∑ i : Coord, star (rMat i 1) * vVec i) - (1 : ℝ) / 6| := by
  have hdot : z12sToComplex (Z12Sqrt2Sqrt5.absSq (dot (rotatedBasis ⟨1, by decide⟩) witnessV)) =
      (29 : ℂ) := by
    rw [r1_v_discrepancy_gt_one_fortieth.1, z12sToComplex_ofInt]; rfl
  have hns : Complex.normSq (z12sToComplex (dot (rotatedBasis ⟨1, by decide⟩) witnessV)) = 29 := by
    apply Complex.ofReal_injective
    rw [← z12sToComplex_absSq]
    exact hdot
  have hp : Complex.normSq (∑ i : Coord, star (rMat i 1) * vVec i) = (29 : ℝ) / 205 := by
    have hinner := rayToVec_normSq_inner (rotatedBasis ⟨1, by decide⟩) witnessV
      (by decide) (by decide)
    rw [hns] at hinner
    have hden : ((rotatedBasis ⟨1, by decide⟩).normSq : ℝ) * (witnessV.normSq : ℝ) = 205 := by
      norm_num [rotatedBasis, coordBasis, witnessV]
    rw [hden] at hinner
    simpa [rMat, basisOfRays, vVec] using hinner
  refine ⟨hp, ?_, ?_⟩
  · rw [hp]; norm_num
  · rw [hp]; norm_num

/-- Complete `COUNTER-APPROX-TRIPLE-FLOOR` theorem: `(rMat, hMat, kMat)` is an orthonormal
triple with all 108 internal cross-discrepancies `≤ 14/591 < 1/40`, yet unit vector `vVec`
attains collision mean `C_T(vVec) = 37454688212/220178010375 < 409/2400 = 1/6 + 6 * (1/40)^2`,
refuting any uniform collision-floor threshold `L > 409/2400` on triples in the `1/40` band.
(Meanwhile `vVec` still violates `[1/6 - 1/40, 1/6 + 1/40]` at `R_1` with discrepancy `31/1230`.) -/
theorem approx_triple_floor_counterexample :
    let T : Fin 3 → CMatrix := ![rMat, hMat, kMat]
    (∀ a : Fin 3, (T a).conjTranspose * T a = 1) ∧
    (∀ r s : Fin 3, r ≠ s → ∀ i j : Coord,
      |Complex.normSq (((T r).conjTranspose * T s) i j) - (1 : ℝ) / 6| < (1 : ℝ) / 40) ∧
    (∑ i : Coord, Complex.normSq (vVec i) = 1) ∧
    ((∑ r : Fin 3, ∑ j : Coord,
      (Complex.normSq (∑ i : Coord, star (T r i j) * vVec i)) ^ 2) / 3 <
      (1 : ℝ) / 6 + 6 * ((1 : ℝ) / 40) ^ 2) ∧
    (1 : ℝ) / 40 < |Complex.normSq (∑ i : Coord, star (T 0 i 1) * vVec i) - (1 : ℝ) / 6| := by
  refine ⟨?_, ?_, vVec_normSq_eq_one, ?_, ?_⟩
  · intro a; fin_cases a <;> simp [rMat_unitary, hMat_unitary, kMat_unitary]
  · intro r s hrs i j
    have h1 := r_h_k_internal_discrepancy_le_14_591 r s hrs i j
    have h2 : (14 : ℝ) / 591 < (1 : ℝ) / 40 := by norm_num
    exact lt_of_le_of_lt h1 h2
  · have hm := vVec_collision_mean_lt_409_2400
    dsimp only at hm
    have hsum : (∑ r : Fin 3, ∑ j : Coord,
        (Complex.normSq (∑ i : Coord, star ((![rMat, hMat, kMat] : Fin 3 → CMatrix) r i j) *
          vVec i)) ^ 2) / 3 =
        ((∑ j : Coord, (Complex.normSq (∑ i : Coord, star (rMat i j) * vVec i)) ^ 2) +
         (∑ j : Coord, (Complex.normSq (∑ i : Coord, star (hMat i j) * vVec i)) ^ 2) +
         (∑ j : Coord, (Complex.normSq (∑ i : Coord, star (kMat i j) * vVec i)) ^ 2)) / 3 := by
      simp [Fin.sum_univ_three]
    rw [hsum]
    have h409 : (1 : ℝ) / 6 + 6 * ((1 : ℝ) / 40) ^ 2 = (409 : ℝ) / 2400 := by norm_num
    rw [h409]
    exact hm.2.2.2.2
  · exact r1_vVec_discrepancy_gt_one_fortieth.2.2

end

end MUB
