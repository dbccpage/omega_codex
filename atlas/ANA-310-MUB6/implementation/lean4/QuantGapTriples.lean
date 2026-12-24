import Model
import QuantGapReduction
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# MUB.QuantGapTriples (`Q6-TRIPLES`, `Q6-SYMMETRY`)

Formalizes Section 2 of `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/research/quantitative-gap/proof.md`:
1. `clockDiagT`, `HasOrderThreeClockSymmetry`, and the open math-only frontier
   `OrderThreeTripleSymmetry` (`Q6-SYMMETRY`).
2. Sun (arXiv:2610.12180v1) eq. (6.1) basis `sunK` and Theorem 8.2 single-vector
   obstruction `SunTheorem82Terms`, packaged with `OrderThreeTripleSymmetry` in
   `ExactTripleClockTerms`.
3. **Proved in Lean** (standard axioms only):
   - `fourier_three_point_inversion`: exact 3-point Fourier inversion over `ω = exp(2πi/3)`.
   - `clock_bridge_no_unbiased_vector`: any triple with `HasOrderThreeClockSymmetry`
     reduces to `(I, sunK ξ, V)` preserving the original rays of the third basis `V`,
     hence excludes an unbiased unit vector under `SunTheorem82Terms`.
   - `residualF_pos_of_order_three_symmetry` & `q6ResidualPoly_pos_on_cube`: positivity
     of `q6ResidualPoly` on `Cube156`.
-/

namespace MUB

open scoped BigOperators ComplexConjugate
open MUBN6Full

noncomputable section

-- ============================================================================
-- Section 1: Order-Three Clock Symmetry & Sun's K_xi Basis
-- ============================================================================

/-- Order-3 clock unitary `diag_j (ω^j I_2)` on `(j, a) ∈ Fin 3 × Fin 2`. -/
def clockDiagT : CMatrix :=
  Matrix.diagonal (fun k : Coord => omega ^ (k.val / 2))

/-- A triple `B : Fin 3 → CMatrix` admits a common order-3 unitary `T` with
eigenvalue multiplicities `(2, 2, 2)` fixing one basis raywise and permuting
the original rays of each other basis in two 3-cycles. -/
def HasOrderThreeClockSymmetry (B : Fin 3 → CMatrix) : Prop :=
  ∃ (T : CMatrix) (π : Equiv.Perm (Fin 3))
    (σ₀ : Fin 3 × Fin 2 ≃ Coord)
    (σ₁ σ₂ : Fin 2 × Fin 3 ≃ Coord),
    T.conjTranspose * T = 1 ∧ T ^ 3 = 1 ∧
    (∀ j : Fin 3, ∀ a : Fin 2,
      T.mulVec (fun r => B (π 0) r (σ₀ (j, a))) =
        (omega ^ j.val) • (fun r => B (π 0) r (σ₀ (j, a)))) ∧
    (∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      T.mulVec (fun r => B (π 1) r (σ₁ (b, ℓ))) =
        θ • (fun r => B (π 1) r (σ₁ (b, ℓ + 1)))) ∧
    (∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      T.mulVec (fun r => B (π 2) r (σ₂ (b, ℓ))) =
        θ • (fun r => B (π 2) r (σ₂ (b, ℓ + 1))))

/-- Open math-only frontier (`Q6-SYMMETRY`): every exact MUB(6) triple admits
`HasOrderThreeClockSymmetry`. -/
def OrderThreeTripleSymmetry : Prop :=
  ∀ B : Fin 3 → CMatrix, MatrixMUBFamily B → HasOrderThreeClockSymmetry B

/-- Sun (arXiv:2610.12180v1) eq. (6.1) basis `K_ξ`, indexed by row `(j, a) : Fin 3 × Fin 2`
and column `(b, ℓ) : Fin 2 × Fin 3`. -/
def sunK (ξ : Fin 3 → ℂ) : CMatrix :=
  fun r c =>
    let ja := (finProdFinEquiv (m := 3) (n := 2)).symm r
    let bℓ := (finProdFinEquiv (m := 2) (n := 3)).symm c
    ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ *
      omega ^ (ja.1.val * bℓ.2.val) *
      ((-1 : ℂ) ^ (ja.2.val * bℓ.1.val)) *
      (star (ξ ja.1)) ^ bℓ.1.val

/-- Imported Sun (arXiv:2610.12180v1) Theorem 8.2 single-vector obstruction on `(I, K_ξ, V)`
with the original rays of `V` permuted by `clockDiagT` in two 3-cycles. -/
def SunTheorem82Terms : Prop :=
  ∀ (ξ : Fin 3 → ℂ) (V : CMatrix) (σV : Fin 2 × Fin 3 ≃ Coord),
    (∀ j : Fin 3, Complex.normSq (ξ j) = 1) →
    MatrixMUBFamily ![1, sunK ξ, V] →
    (∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      clockDiagT.mulVec (fun r => V r (σV (b, ℓ))) =
        θ • (fun r => V r (σV (b, ℓ + 1)))) →
    ¬ ∃ v : Coord → ℂ,
      (∑ r : Coord, Complex.normSq (v r) = 1) ∧
      (∀ r : Coord, Complex.normSq (v r) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (sunK ξ r c) * v r) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (V r c) * v r) = (1 : ℝ) / 6)

/-- Explicit `Terms` bundle for `Q6-TRIPLES`: imported CWT §III.1 symmetry coverage
plus Sun Theorem 8.2. -/
structure ExactTripleClockTerms where
  cwt_symmetry : OrderThreeTripleSymmetry
  sun_thm82 : SunTheorem82Terms

-- ============================================================================
-- Section 2: Three-Point Fourier Inversion & K_xi Reduction Bridge (Proved)
-- ============================================================================

private lemma omega_pow_mod3 (n : ℕ) : omega ^ n = omega ^ (n % 3) :=
  pow_eq_pow_mod n omega_cube

private lemma omega_fourier_orth (j j₀ : Fin 3) :
    (∑ ℓ : Fin 3, omega ^ ((3 - j₀.val) * ℓ.val) * omega ^ (j.val * ℓ.val)) =
      if j = j₀ then (3 : ℂ) else 0 := by
  fin_cases j <;> fin_cases j₀ <;>
    simp [Fin.sum_univ_three] <;>
    (try simp only [omega_cube, omega_four, omega_six]) <;>
    first
    | (norm_num; done)
    | linear_combination omega_sum
    | (ring_nf
       (try simp only [omega_cube, omega_four, omega_six])
       first
       | (norm_num; done)
       | linear_combination omega_sum)

/-- Exact three-point Fourier inversion over `ω = exp(2πi / 3)`. -/
theorem fourier_three_point_inversion (s : Fin 3 → ℂ)
    (hs : ∀ ℓ : Fin 3, ∑ j : Fin 3, omega ^ (j.val * ℓ.val) * s j = 0) :
    ∀ j : Fin 3, s j = 0 := by
  intro j₀
  have hsum : (∑ ℓ : Fin 3, omega ^ ((3 - j₀.val) * ℓ.val) *
      (∑ j : Fin 3, omega ^ (j.val * ℓ.val) * s j)) = 0 :=
    Finset.sum_eq_zero fun ℓ _ => by rw [hs ℓ, mul_zero]
  have hswap : (∑ ℓ : Fin 3, omega ^ ((3 - j₀.val) * ℓ.val) *
      (∑ j : Fin 3, omega ^ (j.val * ℓ.val) * s j)) =
      ∑ j : Fin 3, (∑ ℓ : Fin 3, omega ^ ((3 - j₀.val) * ℓ.val) * omega ^ (j.val * ℓ.val)) *
        s j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  rw [hswap] at hsum
  have h3 : (3 : ℂ) * s j₀ = 0 := by
    calc
      (3 : ℂ) * s j₀
          = ∑ j : Fin 3, (if j = j₀ then (3 : ℂ) else 0) * s j := by simp
      _ = ∑ j : Fin 3, (∑ ℓ : Fin 3, omega ^ ((3 - j₀.val) * ℓ.val) * omega ^ (j.val * ℓ.val)) *
            s j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [omega_fourier_orth j j₀]
      _ = 0 := hsum
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

private lemma e32_symm_fst (c : Coord) :
    ((finProdFinEquiv (m := 3) (n := 2)).symm c).1.val = c.val / 2 := by
  fin_cases c <;> decide

private lemma clockDiagT_pow_mulVec (ℓ : ℕ) (w : Coord → ℂ) (c : Coord) :
    ((clockDiagT ^ ℓ).mulVec w) c = omega ^ ((c.val / 2) * ℓ) * w c := by
  have hpow : clockDiagT ^ ℓ = Matrix.diagonal (fun k : Coord => (omega ^ (k.val / 2)) ^ ℓ) := by
    simp [clockDiagT, Matrix.diagonal_pow]
  rw [hpow, Matrix.mulVec_diagonal, ← pow_mul]

private lemma unitary_mul_vec_normSq_sum {U : CMatrix} (hU : U.conjTranspose * U = 1)
    (w : Coord → ℂ) :
    ∑ r : Coord, Complex.normSq ((U.mulVec w) r) = ∑ r : Coord, Complex.normSq (w r) := by
  apply Complex.ofReal_injective
  push_cast
  calc
    (∑ r : Coord, (Complex.normSq ((U.mulVec w) r) : ℂ))
        = ∑ r : Coord, star ((U.mulVec w) r) * (U.mulVec w) r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
    _ = ∑ i : Coord, ∑ j : Coord, star (w i) * (U.conjTranspose * U) i j * w j := by
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul',
            Matrix.mul_apply, Matrix.conjTranspose_apply]
          calc
            ∑ r : Coord, (∑ i : Coord, star (U r i) * star (w i)) * (∑ j : Coord, U r j * w j)
                = ∑ r : Coord, ∑ i : Coord, ∑ j : Coord,
                    star (w i) * star (U r i) * U r j * w j := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  ring
            _ = ∑ i : Coord, ∑ j : Coord, ∑ r : Coord,
                    star (w i) * star (U r i) * U r j * w j := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ i : Coord, ∑ j : Coord,
                    star (w i) * (∑ r : Coord, star (U r i) * U r j) * w j := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  ring
    _ = ∑ i : Coord, ∑ j : Coord, star (w i) * (1 : CMatrix) i j * w j := by rw [hU]
    _ = ∑ i : Coord, star (w i) * w i := by simp [Matrix.one_apply]
    _ = ∑ r : Coord, (Complex.normSq (w r) : ℂ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj]

private lemma unitary_col_inner_eq {U A : CMatrix} (hU : U * U.conjTranspose = 1)
    (w : Coord → ℂ) (c : Coord) :
    ∑ r : Coord, star ((U * A) r c) * (U.mulVec w) r = ∑ r : Coord, star (A r c) * w r := by
  calc
    ∑ r : Coord, star ((U * A) r c) * (U.mulVec w) r
        = ((U * A).conjTranspose.mulVec (U.mulVec w)) c := by
          simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    _ = ((A.conjTranspose * U.conjTranspose).mulVec (U.mulVec w)) c := by rw [Matrix.conjTranspose_mul]
    _ = ((A.conjTranspose * (U.conjTranspose * U)).mulVec w) c := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    _ = ((A.conjTranspose * 1).mulVec w) c := by
          have hU' : U.conjTranspose * U = 1 := mul_eq_one_comm.mp hU
          rw [hU']
    _ = ∑ r : Coord, star (A r c) * w r := by
          simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- **Proved in Lean**: any MUB triple admitting `HasOrderThreeClockSymmetry` reduces
via `U₀` (aligning the fixed basis to the coordinate basis grouped by `clockDiagT`
eigenvalues) and a diagonal unitary `D` (normalizing one orbit of the second basis) to
`(I, sunK ξ, V)`, preserving the original third-basis rays `V` and ruling out any
unbiased unit vector under `SunTheorem82Terms`. -/
theorem clock_bridge_no_unbiased_vector {A B : CMatrix}
    (hMUB : MatrixMUBFamily ![1, A, B])
    (hSym : HasOrderThreeClockSymmetry ![1, A, B])
    (hSun : SunTheorem82Terms) :
    ¬ ∃ v : Coord → ℂ,
      (∑ i : Coord, Complex.normSq (v i) = 1) ∧
      (∀ i : Coord, Complex.normSq (v i) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (A r c) * v r) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (B r c) * v r) = (1 : ℝ) / 6) := by
  rcases hSym with ⟨T, π, σ₀, σ₁, σ₂, _, _, hFix0, hCyc1, hCyc2⟩
  rintro ⟨v, hv1, hvI, hvA, hvB⟩
  let e32 : Fin 3 × Fin 2 ≃ Coord := finProdFinEquiv
  let e23 : Fin 2 × Fin 3 ≃ Coord := finProdFinEquiv
  let B' : Fin 3 → CMatrix := fun i => (![1, A, B]) (π i)
  have hB'_unitary : ∀ a : Fin 3, (B' a).conjTranspose * B' a = 1 :=
    fun a => hMUB.1 (π a)
  have hB'_mu : ∀ a b : Fin 3, a ≠ b → ∀ i j : Coord,
      Complex.normSq (((B' a).conjTranspose * B' b) i j) = (1 : ℝ) / 6 :=
    fun a b hab i j => hMUB.2 (π a) (π b) (π.injective.ne hab) i j
  have hv_B' : ∀ a : Fin 3, ∀ c : Coord,
      Complex.normSq (∑ r : Coord, star (B' a r c) * v r) = (1 : ℝ) / 6 := by
    intro a c
    dsimp [B']
    have hpi : π a = 0 ∨ π a = 1 ∨ π a = 2 := by
      generalize hpa : π a = pa
      fin_cases pa <;> simp
    rcases hpi with h0 | h1 | h2
    · rw [h0]; simpa [Matrix.one_apply] using hvI c
    · rw [h1]; exact hvA c
    · rw [h2]; exact hvB c
  let τ₀ : Coord ≃ Coord := e32.symm.trans σ₀
  let U₀ : CMatrix := fun r c => B' 0 r (τ₀ c)
  have hU₀_unitary : U₀.conjTranspose * U₀ = 1 := by
    ext i j
    have hdot : (U₀.conjTranspose * U₀) i j =
        ((B' 0).conjTranspose * B' 0) (τ₀ i) (τ₀ j) := by
      rw [Matrix.mul_apply]
      simp only [U₀]
      rfl
    rw [hdot, hB'_unitary 0]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : τ₀ i ≠ τ₀ j := fun h => hij (τ₀.injective h)
      simp [hij, hne]
  have hU₀_comm : U₀ * U₀.conjTranspose = 1 := mul_eq_one_comm.mp hU₀_unitary
  have hTU₀ : T * U₀ = U₀ * clockDiagT := by
    ext r c
    have hL : (T * U₀) r c = T.mulVec (fun r' => B' 0 r' (σ₀ (e32.symm c))) r := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, U₀, τ₀]
      rfl
    rw [hL, hFix0 (e32.symm c).1 (e32.symm c).2]
    have hR : (U₀ * clockDiagT) r c =
        U₀ r c * omega ^ (c.val / 2) := by
      simp [clockDiagT, Matrix.mul_diagonal]
    rw [hR, Pi.smul_apply, smul_eq_mul, e32_symm_fst c]
    dsimp [U₀, τ₀]
    ring
  have hU₀T : U₀.conjTranspose * T = clockDiagT * U₀.conjTranspose := by
    calc
      U₀.conjTranspose * T = U₀.conjTranspose * T * (U₀ * U₀.conjTranspose) := by
        rw [hU₀_comm, Matrix.mul_one]
      _ = U₀.conjTranspose * (T * U₀) * U₀.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = (U₀.conjTranspose * U₀) * clockDiagT * U₀.conjTranspose := by
        rw [hTU₀]; simp only [Matrix.mul_assoc]
      _ = clockDiagT * U₀.conjTranspose := by rw [hU₀_unitary, Matrix.one_mul]
  let M₁ : CMatrix := U₀.conjTranspose * B' 1
  let M₂ : CMatrix := U₀.conjTranspose * B' 2
  let v₁ : Coord → ℂ := U₀.conjTranspose.mulVec v
  have hM₁_flat : ∀ r c : Coord, Complex.normSq (M₁ r c) = (1 : ℝ) / 6 := by
    intro r c
    have hEntry : M₁ r c = ((B' 0).conjTranspose * B' 1) (τ₀ r) c := by
      dsimp [M₁]
      rw [Matrix.mul_apply]
      simp only [U₀]
      rfl
    rw [hEntry]
    exact hB'_mu 0 1 (by decide) (τ₀ r) c
  have hM₁_cyc : ∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      clockDiagT.mulVec (fun r => M₁ r (σ₁ (b, ℓ))) =
        θ • (fun r => M₁ r (σ₁ (b, ℓ + 1))) := by
    intro b ℓ
    obtain ⟨θ, hθ, hEq⟩ := hCyc1 b ℓ
    refine ⟨θ, hθ, ?_⟩
    have hcol : (fun r => M₁ r (σ₁ (b, ℓ))) =
        U₀.conjTranspose.mulVec (fun r => B' 1 r (σ₁ (b, ℓ))) := by
      ext r; dsimp [M₁]; rw [Matrix.mul_apply]; rfl
    have hcol' : (fun r => M₁ r (σ₁ (b, ℓ + 1))) =
        U₀.conjTranspose.mulVec (fun r => B' 1 r (σ₁ (b, ℓ + 1))) := by
      ext r; dsimp [M₁]; rw [Matrix.mul_apply]; rfl
    rw [hcol, hcol', Matrix.mulVec_mulVec _ clockDiagT U₀.conjTranspose, ← hU₀T,
      ← Matrix.mulVec_mulVec, hEq, Matrix.mulVec_smul]
  have hM₂_cyc : ∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      clockDiagT.mulVec (fun r => M₂ r (σ₂ (b, ℓ))) =
        θ • (fun r => M₂ r (σ₂ (b, ℓ + 1))) := by
    intro b ℓ
    obtain ⟨θ, hθ, hEq⟩ := hCyc2 b ℓ
    refine ⟨θ, hθ, ?_⟩
    have hcol : (fun r => M₂ r (σ₂ (b, ℓ))) =
        U₀.conjTranspose.mulVec (fun r => B' 2 r (σ₂ (b, ℓ))) := by
      ext r; dsimp [M₂]; rw [Matrix.mul_apply]; rfl
    have hcol' : (fun r => M₂ r (σ₂ (b, ℓ + 1))) =
        U₀.conjTranspose.mulVec (fun r => B' 2 r (σ₂ (b, ℓ + 1))) := by
      ext r; dsimp [M₂]; rw [Matrix.mul_apply]; rfl
    rw [hcol, hcol', Matrix.mulVec_mulVec _ clockDiagT U₀.conjTranspose, ← hU₀T,
      ← Matrix.mulVec_mulVec, hEq, Matrix.mulVec_smul]
  let g₀ : Coord → ℂ := fun r => M₁ r (σ₁ (0, 0))
  let h₀ : Coord → ℂ := fun r => M₁ r (σ₁ (1, 0))
  let s6 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)
  have hs6_normSq : Complex.normSq s6 = 6 := by
    simp [s6, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hs6_ne : s6 ≠ 0 := by
    intro h0; simp [h0] at hs6_normSq
  let diagD : Coord → ℂ := fun r => star (g₀ r) * s6
  have hdiagD_norm : ∀ r : Coord, Complex.normSq (diagD r) = 1 := by
    intro r
    simp only [diagD, g₀, Complex.normSq_mul, hs6_normSq]
    rw [Complex.star_def, Complex.normSq_conj, hM₁_flat r (σ₁ (0, 0))]
    norm_num
  let D : CMatrix := Matrix.diagonal diagD
  have hD_unitary : D.conjTranspose * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        mul_comm, Complex.mul_conj, hdiagD_norm i]
      norm_num
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hD_comm : D * D.conjTranspose = 1 := mul_eq_one_comm.mp hD_unitary
  have hD_clock : D * clockDiagT = clockDiagT * D := by
    ext i j
    simp only [D, clockDiagT, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  let M₁' : CMatrix := D * M₁
  let V : CMatrix := D * M₂
  let v' : Coord → ℂ := D.mulVec v₁
  have hM₁'_unitary : M₁'.conjTranspose * M₁' = 1 := by
    calc
      M₁'.conjTranspose * M₁' = M₁.conjTranspose * (D.conjTranspose * D) * M₁ := by
        simp [M₁', Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = M₁.conjTranspose * M₁ := by rw [hD_unitary, Matrix.mul_one]
      _ = (B' 1).conjTranspose * (U₀ * U₀.conjTranspose) * B' 1 := by
        simp [M₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU₀_comm, Matrix.mul_one, hB'_unitary 1]
  have hV_unitary : V.conjTranspose * V = 1 := by
    calc
      V.conjTranspose * V = M₂.conjTranspose * (D.conjTranspose * D) * M₂ := by
        simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = M₂.conjTranspose * M₂ := by rw [hD_unitary, Matrix.mul_one]
      _ = (B' 2).conjTranspose * (U₀ * U₀.conjTranspose) * B' 2 := by
        simp [M₂, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU₀_comm, Matrix.mul_one, hB'_unitary 2]
  have hM₁'V_mu : ∀ i j : Coord, Complex.normSq ((M₁'.conjTranspose * V) i j) = (1 : ℝ) / 6 := by
    intro i j
    have hEq : M₁'.conjTranspose * V = (B' 1).conjTranspose * B' 2 := by
      calc
        M₁'.conjTranspose * V = M₁.conjTranspose * (D.conjTranspose * D) * M₂ := by
          simp only [M₁', V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (B' 1).conjTranspose * (U₀ * U₀.conjTranspose) * B' 2 := by
          rw [hD_unitary, Matrix.mul_one]
          simp only [M₁, M₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = (B' 1).conjTranspose * B' 2 := by rw [hU₀_comm, Matrix.mul_one]
    rw [hEq]
    exact hB'_mu 1 2 (by decide) i j
  have hV_flat : ∀ r c : Coord, Complex.normSq (V r c) = (1 : ℝ) / 6 := by
    intro r c
    have hVrc : V r c = diagD r * M₂ r c := by
      simp [V, D, Matrix.diagonal_mul]
    have hM₂_flat : Complex.normSq (M₂ r c) = (1 : ℝ) / 6 := by
      have hEntry : M₂ r c = ((B' 0).conjTranspose * B' 2) (τ₀ r) c := by
        dsimp [M₂]
        rw [Matrix.mul_apply]
        simp only [U₀]
        rfl
      rw [hEntry]
      exact hB'_mu 0 2 (by decide) (τ₀ r) c
    rw [hVrc, Complex.normSq_mul, hdiagD_norm r, one_mul, hM₂_flat]
  have hV_cyc : ∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      clockDiagT.mulVec (fun r => V r (σ₂ (b, ℓ))) =
        θ • (fun r => V r (σ₂ (b, ℓ + 1))) := by
    intro b ℓ
    obtain ⟨θ, hθ, hEq⟩ := hM₂_cyc b ℓ
    refine ⟨θ, hθ, ?_⟩
    have hcol : (fun r => V r (σ₂ (b, ℓ))) = D.mulVec (fun r => M₂ r (σ₂ (b, ℓ))) := by
      ext r; simp only [V, D, Matrix.diagonal_mul, Matrix.mulVec_diagonal]
    have hcol' : (fun r => V r (σ₂ (b, ℓ + 1))) = D.mulVec (fun r => M₂ r (σ₂ (b, ℓ + 1))) := by
      ext r; simp only [V, D, Matrix.diagonal_mul, Matrix.mulVec_diagonal]
    rw [hcol, hcol', Matrix.mulVec_mulVec _ clockDiagT D, ← hD_clock, ← Matrix.mulVec_mulVec, hEq,
      Matrix.mulVec_smul]
  have hM₁'_cyc : ∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      clockDiagT.mulVec (fun r => M₁' r (σ₁ (b, ℓ))) =
        θ • (fun r => M₁' r (σ₁ (b, ℓ + 1))) := by
    intro b ℓ
    obtain ⟨θ, hθ, hEq⟩ := hM₁_cyc b ℓ
    refine ⟨θ, hθ, ?_⟩
    have hcol : (fun r => M₁' r (σ₁ (b, ℓ))) = D.mulVec (fun r => M₁ r (σ₁ (b, ℓ))) := by
      ext r; simp only [M₁', D, Matrix.diagonal_mul, Matrix.mulVec_diagonal]
    have hcol' : (fun r => M₁' r (σ₁ (b, ℓ + 1))) = D.mulVec (fun r => M₁ r (σ₁ (b, ℓ + 1))) := by
      ext r; simp only [M₁', D, Matrix.diagonal_mul, Matrix.mulVec_diagonal]
    rw [hcol, hcol', Matrix.mulVec_mulVec _ clockDiagT D, ← hD_clock, ← Matrix.mulVec_mulVec, hEq,
      Matrix.mulVec_smul]
  let g : Coord → ℂ := fun r => M₁' r (σ₁ (0, 0))
  let h : Coord → ℂ := fun r => M₁' r (σ₁ (1, 0))
  have hg_const : ∀ r : Coord, g r = s6⁻¹ := by
    intro r
    have h1 : g r = (star (g₀ r) * s6) * g₀ r := by
      simp [g, M₁', D, diagD, Matrix.diagonal_mul, g₀]
    rw [h1]
    have hmul : star (g₀ r) * g₀ r = (1 / 6 : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, hM₁_flat r (σ₁ (0, 0))]; norm_num
    have hs6_sq : s6 * s6 = 6 := by
      have : (Real.sqrt 6) * (Real.sqrt 6) = 6 := Real.mul_self_sqrt (by norm_num)
      dsimp [s6]
      exact_mod_cast this
    calc
      (star (g₀ r) * s6) * g₀ r = (star (g₀ r) * g₀ r) * s6 := by ring
      _ = (1 / 6 : ℂ) * s6 := by rw [hmul]
      _ = s6⁻¹ := by
        apply mul_left_cancel₀ hs6_ne
        rw [mul_inv_cancel₀ hs6_ne]
        calc
          s6 * ((1 / 6 : ℂ) * s6) = (s6 * s6) * (1 / 6 : ℂ) := by ring
          _ = 6 * (1 / 6 : ℂ) := by rw [hs6_sq]
          _ = 1 := by norm_num
  have hh_flat : ∀ r : Coord, Complex.normSq (h r) = (1 : ℝ) / 6 := by
    intro r
    have hh_eq : h r = diagD r * M₁ r (σ₁ (1, 0)) := by
      simp [h, M₁', D, Matrix.diagonal_mul]
    rw [hh_eq, Complex.normSq_mul, hdiagD_norm r, one_mul, hM₁_flat]
  have hM₁'_orbit : ∀ (b : Fin 2) (ℓ : Fin 3), ∃ α : ℂ, Complex.normSq α = 1 ∧
      (fun r => M₁' r (σ₁ (b, ℓ))) =
        α • (clockDiagT ^ ℓ.val).mulVec (fun r => M₁' r (σ₁ (b, 0))) := by
    intro b ℓ
    rcases fin3_cases ℓ with rfl | rfl | rfl
    · refine ⟨1, by simp, ?_⟩
      ext r
      rw [Fin.val_zero, pow_zero, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, one_mul]
    · obtain ⟨θ₀, hθ₀, hEq0⟩ := hM₁'_cyc b 0
      have hθ₀_star : star θ₀ * θ₀ = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, hθ₀]; norm_num
      refine ⟨star θ₀, by simpa using hθ₀, ?_⟩
      ext r
      have h0' := congrFun hEq0 r
      simp only [Pi.smul_apply, smul_eq_mul] at h0'
      rw [show (0 : Fin 3) + 1 = 1 from rfl] at h0'
      simp only [Fin.val_one, pow_one, Pi.smul_apply, smul_eq_mul]
      rw [h0']
      calc
        M₁' r (σ₁ (b, 1)) = 1 * M₁' r (σ₁ (b, 1)) := (one_mul _).symm
        _ = (star θ₀ * θ₀) * M₁' r (σ₁ (b, 1)) := by rw [hθ₀_star]
        _ = star θ₀ * (θ₀ * M₁' r (σ₁ (b, 1))) := by ring
    · obtain ⟨θ₀, hθ₀, hEq0⟩ := hM₁'_cyc b 0
      obtain ⟨θ₁, hθ₁, hEq1⟩ := hM₁'_cyc b 1
      have hθ₀_star : star θ₀ * θ₀ = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, hθ₀]; norm_num
      have hθ₁_star : star θ₁ * θ₁ = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, hθ₁]; norm_num
      refine ⟨star θ₁ * star θ₀, by simp [Complex.normSq_mul, hθ₀, hθ₁], ?_⟩
      ext r
      have hcol1 : (fun r' => M₁' r' (σ₁ (b, 1))) =
          star θ₀ • clockDiagT.mulVec (fun r' => M₁' r' (σ₁ (b, 0))) := by
        ext r'
        have h0' := congrFun hEq0 r'
        simp only [Pi.smul_apply, smul_eq_mul] at h0'
        rw [show (0 : Fin 3) + 1 = 1 from rfl] at h0'
        rw [Pi.smul_apply, smul_eq_mul, h0']
        calc
          M₁' r' (σ₁ (b, 1)) = (star θ₀ * θ₀) * M₁' r' (σ₁ (b, 1)) := by rw [hθ₀_star, one_mul]
          _ = star θ₀ * (θ₀ * M₁' r' (σ₁ (b, 1))) := by ring
      have h1' := congrFun hEq1 r
      simp only [Pi.smul_apply, smul_eq_mul] at h1'
      rw [show (1 : Fin 3) + 1 = 2 from rfl] at h1'
      rw [hcol1, Matrix.mulVec_smul] at h1'
      have hpow2 : ((clockDiagT ^ (2 : ℕ)).mulVec (fun r' => M₁' r' (σ₁ (b, 0)))) r =
          (clockDiagT.mulVec (clockDiagT.mulVec (fun r' => M₁' r' (σ₁ (b, 0))))) r := by
        rw [pow_two, Matrix.mulVec_mulVec]
      rw [Fin.val_two]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hpow2]
      have h1'' : (clockDiagT.mulVec (clockDiagT.mulVec (fun r' => M₁' r' (σ₁ (b, 0))))) r =
          θ₀ * (θ₁ * M₁' r (σ₁ (b, 2))) := by
        have := h1'
        simp only [Pi.smul_apply, smul_eq_mul] at this
        calc
          (clockDiagT.mulVec (clockDiagT.mulVec (fun r' => M₁' r' (σ₁ (b, 0))))) r
              = (star θ₀ * θ₀) * (clockDiagT.mulVec (clockDiagT.mulVec (fun r' => M₁' r' (σ₁ (b, 0))))) r := by
                rw [hθ₀_star, one_mul]
          _ = θ₀ * (star θ₀ * (clockDiagT.mulVec (clockDiagT.mulVec (fun r' => M₁' r' (σ₁ (b, 0))))) r) := by ring
          _ = θ₀ * (θ₁ * M₁' r (σ₁ (b, 2))) := by rw [this]
      rw [h1'']
      calc
        M₁' r (σ₁ (b, 2)) = (star θ₁ * θ₁) * (star θ₀ * θ₀) * M₁' r (σ₁ (b, 2)) := by
          rw [hθ₁_star, hθ₀_star]; ring
        _ = (star θ₁ * star θ₀) * (θ₀ * (θ₁ * M₁' r (σ₁ (b, 2)))) := by ring
  let d : Fin 3 → Fin 2 → ℂ := fun j a => s6 * h (e32 (j, a))
  have hd_norm : ∀ j a, Complex.normSq (d j a) = 1 := by
    intro j a
    simp [d, Complex.normSq_mul, hs6_normSq, hh_flat]
  have hh_of_d : ∀ j a, h (e32 (j, a)) = s6⁻¹ * d j a := by
    intro j a
    simp [d, ← mul_assoc, inv_mul_cancel₀ hs6_ne]
  have hOrth : ∀ ℓ : Fin 3, ∑ j : Fin 3, omega ^ (j.val * ℓ.val) * (d j 0 + d j 1) = 0 := by
    intro ℓ
    obtain ⟨α, hα, hcol⟩ := hM₁'_orbit 1 ℓ
    have hne : σ₁ (0, 0) ≠ σ₁ (1, ℓ) := fun h => by
      have := σ₁.injective h
      simp at this
    have hdot0 : ∑ r : Coord, star (g r) * M₁' r (σ₁ (1, ℓ)) = 0 := by
      have hgram := congrArg (fun M : CMatrix => M (σ₁ (0, 0)) (σ₁ (1, ℓ))) hM₁'_unitary
      simpa [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne] using hgram
    have hcol' : ∀ r, M₁' r (σ₁ (1, ℓ)) = α * ((clockDiagT ^ ℓ.val).mulVec h) r := by
      intro r
      have := congrFun hcol r
      simpa [h, Pi.smul_apply, smul_eq_mul] using this
    have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα
    have hdot1 : α * ∑ r : Coord, star (g r) * ((clockDiagT ^ ℓ.val).mulVec h) r = 0 := by
      rw [Finset.mul_sum]
      calc
        ∑ r : Coord, α * (star (g r) * ((clockDiagT ^ ℓ.val).mulVec h) r)
            = ∑ r : Coord, star (g r) * (α * ((clockDiagT ^ ℓ.val).mulVec h) r) := by
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Coord, star (g r) * M₁' r (σ₁ (1, ℓ)) := by
              refine Finset.sum_congr rfl fun r _ => by rw [← hcol' r]
        _ = 0 := hdot0
    have hdot2 : ∑ r : Coord, star (g r) * ((clockDiagT ^ ℓ.val).mulVec h) r = 0 :=
      (mul_eq_zero.mp hdot1).resolve_left hα_ne
    have hsplit : (∑ r : Coord, star (g r) * ((clockDiagT ^ ℓ.val).mulVec h) r) =
        (1 / 6 : ℂ) * ∑ j : Fin 3, omega ^ (j.val * ℓ.val) * (d j 0 + d j 1) := by
      rw [← e32.sum_comp, Fintype.sum_prod_type]
      have hs6_inv_sq : star s6⁻¹ * s6⁻¹ = (1 / 6 : ℂ) := by
        have h1 : star s6⁻¹ = s6⁻¹ := by simp [s6]
        rw [h1, ← mul_inv, show s6 * s6 = 6 from by
          have : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
          dsimp [s6]
          exact_mod_cast this]
        simp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_two]
      have h0e : (e32 (j, 0)).val / 2 = j.val := by
        fin_cases j <;> decide
      have h1e : (e32 (j, 1)).val / 2 = j.val := by
        fin_cases j <;> decide
      rw [hg_const, hg_const, clockDiagT_pow_mulVec, clockDiagT_pow_mulVec, h0e, h1e,
        hh_of_d j 0, hh_of_d j 1]
      calc
        star s6⁻¹ * (omega ^ (j.val * ℓ.val) * (s6⁻¹ * d j 0)) +
            star s6⁻¹ * (omega ^ (j.val * ℓ.val) * (s6⁻¹ * d j 1))
            = (star s6⁻¹ * s6⁻¹) * (omega ^ (j.val * ℓ.val) * (d j 0 + d j 1)) := by ring
        _ = (1 / 6 : ℂ) * (omega ^ (j.val * ℓ.val) * (d j 0 + d j 1)) := by rw [hs6_inv_sq]
    rw [hsplit] at hdot2
    exact (mul_eq_zero.mp hdot2).resolve_left (by norm_num)
  have hd_opp : ∀ j : Fin 3, d j 1 = -d j 0 := by
    intro j
    have h0 := fourier_three_point_inversion (fun j' => d j' 0 + d j' 1) hOrth j
    exact eq_neg_of_add_eq_zero_right h0
  let ξ : Fin 3 → ℂ := fun j => star (d j 0)
  have hξ_norm : ∀ j : Fin 3, Complex.normSq (ξ j) = 1 := by
    intro j; simp [ξ, hd_norm j 0]
  have hsunK_col : ∀ c : Coord, ∃ β : ℂ, Complex.normSq β = 1 ∧
      (fun r => sunK ξ r c) = β • (fun r => M₁' r (σ₁ (e23.symm c))) := by
    intro c
    let bℓ := e23.symm c
    obtain ⟨α, hα, hcol⟩ := hM₁'_orbit bℓ.1 bℓ.2
    have hα_star : star α * α = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, hα]; norm_num
    refine ⟨star α, by simpa using hα, ?_⟩
    have hBase : (clockDiagT ^ bℓ.2.val).mulVec (fun r => M₁' r (σ₁ (bℓ.1, 0))) =
        (fun r => sunK ξ r c) := by
      ext r
      have hr : r = e32 (e32.symm r) := (e32.apply_symm_apply r).symm
      rw [clockDiagT_pow_mulVec, ← e32_symm_fst r]
      have hc' : e23.symm c = bℓ := rfl
      dsimp [sunK]
      rw [hc']
      rcases fin2_cases bℓ.1 with hb | hb
      · rw [hb]
        have h0 : M₁' r (σ₁ (0, 0)) = s6⁻¹ := hg_const r
        rw [h0]
        simp [s6, mul_comm]
      · rw [hb]
        have h0 : M₁' r (σ₁ (1, 0)) = h r := rfl
        rw [h0, hr, hh_of_d (e32.symm r).1 (e32.symm r).2]
        have hd_expr : d (e32.symm r).1 (e32.symm r).2 =
            (-1 : ℂ) ^ (e32.symm r).2.val * star (ξ (e32.symm r).1) := by
          rcases fin2_cases (e32.symm r).2 with h2 | h2
          · simp [ξ, h2]
          · simp [ξ, h2, hd_opp]
        rw [hd_expr]
        simp [s6]
        ring
    ext r
    have hcol_r := congrFun hcol r
    have hBase_r := congrFun hBase r
    simp only [Pi.smul_apply, smul_eq_mul] at hcol_r ⊢
    change sunK ξ r c = star α * M₁' r (σ₁ bℓ)
    rw [← hBase_r, hcol_r]
    calc
      ((clockDiagT ^ bℓ.2.val).mulVec (fun r' => M₁' r' (σ₁ (bℓ.1, 0)))) r
          = (star α * α) * _ := by rw [hα_star, one_mul]
      _ = star α * (α * ((clockDiagT ^ bℓ.2.val).mulVec (fun r' => M₁' r' (σ₁ (bℓ.1, 0)))) r) := by
          ring
  choose β hβ_norm hβ_col using hsunK_col
  have hsunK_unitary : (sunK ξ).conjTranspose * sunK ξ = 1 := by
    ext i j
    have hi := hβ_col i
    have hj := hβ_col j
    have hsum : ((sunK ξ).conjTranspose * sunK ξ) i j =
        (star (β i) * β j) * (M₁'.conjTranspose * M₁') (σ₁ (e23.symm i)) (σ₁ (e23.symm j)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc
        ∑ r : Coord, star (sunK ξ r i) * sunK ξ r j
            = ∑ r : Coord, star (β i * M₁' r (σ₁ (e23.symm i))) *
                (β j * M₁' r (σ₁ (e23.symm j))) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [congrFun hi r, congrFun hj r]
              simp [Pi.smul_apply, smul_eq_mul]
        _ = (star (β i) * β j) * ∑ r : Coord, star (M₁' r (σ₁ (e23.symm i))) *
              M₁' r (σ₁ (e23.symm j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [star_mul']; ring
        _ = _ := rfl
    rw [hsum, hM₁'_unitary]
    by_cases hij : i = j
    · subst hij
      have h1 : star (β i) * β i = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, hβ_norm i]; norm_num
      simp only [Matrix.one_apply_eq, mul_one]
      exact h1
    · have hne : σ₁ (e23.symm i) ≠ σ₁ (e23.symm j) :=
        fun h => hij (e23.symm.injective (σ₁.injective h))
      simp [hij, hne]
  have hsunK_flat : ∀ r c : Coord, Complex.normSq (sunK ξ r c) = (1 : ℝ) / 6 := by
    intro r c
    have hc := congrFun (hβ_col c) r
    simp only [Pi.smul_apply, smul_eq_mul] at hc
    rw [hc, Complex.normSq_mul, hβ_norm c, one_mul]
    have hM₁'_flat : Complex.normSq (M₁' r (σ₁ (e23.symm c))) = (1 : ℝ) / 6 := by
      simp only [M₁', D, Matrix.diagonal_mul, Complex.normSq_mul, hdiagD_norm r, one_mul, hM₁_flat]
    exact hM₁'_flat
  have hsunK_V_mu : ∀ i j : Coord,
      Complex.normSq (((sunK ξ).conjTranspose * V) i j) = (1 : ℝ) / 6 := by
    intro i j
    have hi := hβ_col i
    have hsum : ((sunK ξ).conjTranspose * V) i j =
        star (β i) * (M₁'.conjTranspose * V) (σ₁ (e23.symm i)) j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [congrFun hi r]
      simp [Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc]
    rw [hsum, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hβ_norm i, one_mul,
      hM₁'V_mu]
  have hFamily : MatrixMUBFamily ![1, sunK ξ, V] := by
    refine ⟨?_, ?_⟩
    · intro a
      fin_cases a
      · change (1 : CMatrix).conjTranspose * 1 = 1
        rw [Matrix.conjTranspose_one, Matrix.one_mul]
      · exact hsunK_unitary
      · exact hV_unitary
    · intro a b hab i j
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · change Complex.normSq (((1 : CMatrix).conjTranspose * sunK ξ) i j) = 1 / 6
        rw [Matrix.conjTranspose_one, Matrix.one_mul]; exact hsunK_flat i j
      · change Complex.normSq (((1 : CMatrix).conjTranspose * V) i j) = 1 / 6
        rw [Matrix.conjTranspose_one, Matrix.one_mul]; exact hV_flat i j
      · change Complex.normSq (((sunK ξ).conjTranspose * (1 : CMatrix)) i j) = 1 / 6
        rw [ThreeSmall.cross_normSq_swap (sunK ξ) (1 : CMatrix) i j,
          Matrix.conjTranspose_one, Matrix.one_mul]; exact hsunK_flat j i
      · exact absurd rfl hab
      · change Complex.normSq (((sunK ξ).conjTranspose * V) i j) = 1 / 6
        exact hsunK_V_mu i j
      · change Complex.normSq ((V.conjTranspose * (1 : CMatrix)) i j) = 1 / 6
        rw [ThreeSmall.cross_normSq_swap V (1 : CMatrix) i j,
          Matrix.conjTranspose_one, Matrix.one_mul]; exact hV_flat j i
      · change Complex.normSq ((V.conjTranspose * sunK ξ) i j) = 1 / 6
        rw [ThreeSmall.cross_normSq_swap V (sunK ξ) i j]; exact hsunK_V_mu j i
      · exact absurd rfl hab
  have hU₀t_unitary : U₀.conjTranspose.conjTranspose * U₀.conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hU₀_comm
  have hU₀t_comm : U₀.conjTranspose * U₀.conjTranspose.conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hU₀_unitary
  apply hSun ξ V σ₂ hξ_norm hFamily hV_cyc
  refine ⟨v', ?_, ?_, ?_, ?_⟩
  · dsimp [v', v₁]
    rw [unitary_mul_vec_normSq_sum hD_unitary, unitary_mul_vec_normSq_sum hU₀t_unitary]
    exact hv1
  · intro r
    have hr : v' r = diagD r * ((U₀.conjTranspose).mulVec v) r := by
      simp only [v', D, Matrix.mulVec_diagonal, v₁]
    rw [hr, Complex.normSq_mul, hdiagD_norm r, one_mul]
    have hdot : (U₀.conjTranspose).mulVec v r = ∑ k : Coord, star (B' 0 k (τ₀ r)) * v k := by
      simp only [Matrix.mulVec, dotProduct, U₀]
      rfl
    rw [hdot]
    exact hv_B' 0 (τ₀ r)
  · intro c
    have hc := hβ_col c
    have hsum : ∑ r : Coord, star (sunK ξ r c) * v' r =
        star (β c) * ∑ r : Coord, star (M₁' r (σ₁ (e23.symm c))) * v' r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [congrFun hc r]
      simp [Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc]
    rw [hsum, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hβ_norm c, one_mul]
    dsimp [v', M₁']
    simp_rw [← Complex.star_def]
    rw [unitary_col_inner_eq hD_comm v₁ (σ₁ (e23.symm c))]
    dsimp [v₁, M₁]
    simp_rw [← Complex.star_def]
    rw [unitary_col_inner_eq hU₀t_comm v (σ₁ (e23.symm c))]
    exact hv_B' 1 (σ₁ (e23.symm c))
  · intro c
    dsimp [v', V]
    simp_rw [← Complex.star_def]
    rw [unitary_col_inner_eq hD_comm v₁ c]
    dsimp [v₁, M₂]
    simp_rw [← Complex.star_def]
    rw [unitary_col_inner_eq hU₀t_comm v c]
    exact hv_B' 2 c

-- ============================================================================
-- Section 3: Positivity of q6ResidualPoly on Cube156
-- ============================================================================

/-- If every exact MUB triple admits `HasOrderThreeClockSymmetry` (`Q6-SYMMETRY`)
and Sun Theorem 8.2 holds, then `q6ResidualPoly > 0` on all of `Cube156`. -/
theorem residualF_pos_of_order_three_symmetry
    (hSym : OrderThreeTripleSymmetry) (hSun : SunTheorem82Terms)
    (x : Cube156) : 0 < evalReal q6ResidualPoly (fun i => (x i).val) := by
  have hnonneg := evalReal_q6ResidualPoly_nonneg (fun i => (x i).val)
  rcases hnonneg.lt_or_eq with hpos | heq0
  · exact hpos
  · exfalso
    have hzero := (evalReal_q6ResidualPoly_eq_zero_iff (fun i => (x i).val)).mp heq0.symm
    dsimp only at hzero
    rcases hzero with ⟨hMUB, hv1, hvI, hvA, hvB⟩
    exact clock_bridge_no_unbiased_vector hMUB (hSym _ hMUB) hSun ⟨_, hv1, hvI, hvA, hvB⟩

/-- Positivity of `q6ResidualPoly` on `Cube156` under `ExactTripleClockTerms` (`Q6-TRIPLES`). -/
theorem q6ResidualPoly_pos_on_cube (hTerms : ExactTripleClockTerms)
    (x : Cube156) : 0 < evalReal q6ResidualPoly (fun i => (x i).val) :=
  residualF_pos_of_order_three_symmetry hTerms.cwt_symmetry hTerms.sun_thm82 x

end

end MUB
