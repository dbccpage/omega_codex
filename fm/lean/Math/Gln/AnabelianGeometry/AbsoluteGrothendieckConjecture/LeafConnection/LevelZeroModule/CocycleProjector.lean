import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open Matrix
noncomputable section

structure vectorRelationData (A : Type) [CommRing A] (R f : ℕ) where
  d : Fin R → A
  ρ : Matrix (Fin f) (Fin R) A
  u : Matrix (Fin R) (Fin f) A
  r0 : Fin R
  hd : ρ *ᵥ d = 0
  hu : ρ * u = d r0 • (1 : Matrix (Fin f) (Fin f) A)

namespace vectorRelationData
variable {A B : Type} [CommRing A] [CommRing B] {R f : ℕ} (X : vectorRelationData A R f)

def D : A := X.d X.r0
def E : Matrix (Fin R) (Fin R) A := vecMulVec X.d (Pi.single X.r0 1)
def P : Matrix (Fin R) (Fin R) A := X.D • 1 - X.E
def Q : Matrix (Fin R) (Fin R) A := X.D • 1 - X.u * X.ρ
def e : Matrix (Fin R) (Fin R) A := X.P * X.Q
def map (φ : A →+* B) : vectorRelationData B R f where
  d := fun r => φ (X.d r)
  ρ := X.ρ.map φ
  u := X.u.map φ
  r0 := X.r0
  hd := funext fun k => by
    have := congrArg φ (congrFun X.hd k)
    simpa [mulVec, dotProduct] using this
  hu := by
    rw [← Matrix.map_mul, X.hu]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem map_D (φ : A →+* B) : (X.map φ).D = φ X.D := rfl
theorem map_E (φ : A →+* B) : (X.map φ).E = X.E.map φ := by
  ext i j
  by_cases h : j = X.r0 <;> simp [E, map, vecMulVec_apply, h, Pi.single_apply]
theorem map_D1 (φ : A →+* B) :
    (X.D • (1 : Matrix (Fin R) (Fin R) A)).map φ = φ X.D • (1 : Matrix (Fin R) (Fin R) B) := by
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]
theorem map_P (φ : A →+* B) : (X.map φ).P = X.P.map φ := by
  rw [P, P, Matrix.map_sub _ (map_sub φ), map_D1, map_E, map_D]
theorem map_Q (φ : A →+* B) : (X.map φ).Q = X.Q.map φ := by
  rw [Q, Q, Matrix.map_sub _ (map_sub φ), map_D1, Matrix.map_mul]; rfl
theorem map_e (φ : A →+* B) : (X.map φ).e = X.e.map φ := by
  rw [e, e, Matrix.map_mul, map_P, map_Q]

theorem E_vec (ψ : Fin R → A) : X.E *ᵥ ψ = ψ X.r0 • X.d := by
  ext i
  simp [E, mulVec, dotProduct, vecMulVec_apply, Pi.single_apply, mul_comm]
theorem mul_E {ι : Type} (M : Matrix ι (Fin R) A) : M * X.E = vecMulVec (M *ᵥ X.d) (Pi.single X.r0 1) := by
  ext i j
  simp [E, mul_apply, mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul, mul_assoc]
theorem P_vec (ψ : Fin R → A) : X.P *ᵥ ψ = X.D • ψ - ψ X.r0 • X.d := by
  rw [P, sub_mulVec, E_vec, smul_mulVec, one_mulVec]
theorem P_d : X.P *ᵥ X.d = 0 := by rw [P_vec, D, sub_self]
theorem P_E : X.P * X.E = 0 := by rw [mul_E, P_d]; simp
theorem ρ_E : X.ρ * X.E = 0 := by rw [mul_E, X.hd]; simp
theorem P_P : X.P * X.P = X.D • X.P := by
  have : X.P * X.P = X.P * (X.D • 1 - X.E) := rfl
  rw [this, Matrix.mul_sub, P_E]; simp
theorem ρ_P : X.ρ * X.P = X.D • X.ρ := by rw [P, Matrix.mul_sub, ρ_E]; simp
theorem ρ_Q : X.ρ * X.Q = 0 := by rw [Q, Matrix.mul_sub, ← Matrix.mul_assoc, X.hu]; simp [D]
theorem ρ_e : X.ρ * X.e = 0 := by rw [e, ← Matrix.mul_assoc, ρ_P, Matrix.smul_mul, ρ_Q, smul_zero]
theorem Q_fix {ι : Type} {Y : Matrix (Fin R) ι A} (hY : X.ρ * Y = 0) : X.Q * Y = X.D • Y := by
  rw [Q, Matrix.sub_mul, Matrix.mul_assoc, hY]; simp
theorem e_fix {ι : Type} {Y : Matrix (Fin R) ι A} (hY : X.ρ * Y = 0) : X.e * (X.P * Y) = X.D ^ 2 • (X.P * Y) := by
  rw [e, Matrix.mul_assoc, X.Q_fix (by rw [← Matrix.mul_assoc, ρ_P, Matrix.smul_mul, hY, smul_zero]),
    Matrix.mul_smul, ← Matrix.mul_assoc, P_P, Matrix.smul_mul, smul_smul, sq]
theorem e_e : X.e * X.e = X.D ^ 2 • X.e := X.e_fix X.ρ_Q
theorem P_e : X.P * X.e = X.D • X.e := by rw [e, ← Matrix.mul_assoc, P_P, Matrix.smul_mul]
theorem e_tr {n : ℕ} (hn : R = n + f + 1) : X.e.trace = (n : A) * X.D ^ 2 := by
  have h1 : X.Q.trace = X.D * R - X.D * f := by
    rw [Q, trace_sub, trace_mul_comm, X.hu]; simp [D]
  have h2 : X.E.trace = X.D := by simp [E, trace, vecMulVec_apply, Pi.single_apply, D]
  have h3 : (R : A) = n + f + 1 := by rw [hn]; push_cast; rfl
  rw [e, P, Matrix.sub_mul, trace_sub, trace_mul_comm X.E, X.Q_fix X.ρ_E, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, trace_smul, h1, h2, h3, smul_eq_mul, smul_eq_mul]
  ring

theorem e_iff [IsDomain A] (hD : X.D ≠ 0) (ψ : Fin R → A) :
    X.e *ᵥ ψ = X.D ^ 2 • ψ ↔ X.ρ *ᵥ ψ = 0 ∧ ψ X.r0 = 0 := by
  constructor
  · intro h
    constructor
    · have := congrArg (X.ρ *ᵥ ·) h
      simp only [mulVec_mulVec, ρ_e, zero_mulVec, mulVec_smul] at this
      exact (smul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hD)
    · have := congrFun h X.r0
      rw [e, ← mulVec_mulVec, P_vec] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D, mul_comm (X.d X.r0), sub_self] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hD)
  · rintro ⟨h1, h2⟩
    rw [e, ← mulVec_mulVec, Q, sub_mulVec, ← mulVec_mulVec, h1, mulVec_zero, sub_zero, smul_mulVec, one_mulVec,
      mulVec_smul, P_vec, h2, zero_smul, sub_zero, smul_smul, sq]

section Gal
variable (τ : A →+* A) {U V : Matrix (Fin R) (Fin R) A} (hVU : V * U = 1)
include hVU

theorem ρ_V [IsDomain A] (hD : τ X.D ≠ 0) (hρ : ∀ k, ∃ c, ∀ r, ∑ l, U r l * τ (X.ρ k l) = c * X.ρ k r)
    {ι : Type} {Y : Matrix (Fin R) ι A} (hY : X.ρ.map τ * Y = 0) : X.ρ * (Vᵀ * Y) = 0 := by
  choose c hc using hρ
  have h1 : X.ρ.map τ * Uᵀ = diagonal c * X.ρ := by
    ext k r
    rw [diagonal_mul, ← hc, mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : diagonal c * X.ρ * Vᵀ = X.ρ.map τ := by
    rw [← h1, Matrix.mul_assoc, ← transpose_mul, hVU, transpose_one, Matrix.mul_one]
  have hc0 : ∀ k, c k ≠ 0 := fun k h0 => hD <| by
    have h3 := congrFun (congrFun (X.map τ).hu k) k
    rw [show (X.map τ).ρ = X.ρ.map τ from rfl, ← h2, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul, h0,
      zero_mul] at h3
    simpa [map, D] using h3.symm
  ext k j
  have h4 := congrFun (congrFun hY k) j
  rw [← h2, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul] at h4
  exact (mul_eq_zero.mp h4).resolve_left (hc0 k)

theorem J_inv (hd : Uᵀ *ᵥ X.d = fun r => τ (X.d r)) :
    X.P.map τ * Uᵀ * (X.P * Vᵀ) * X.e.map τ = (X.D * τ X.D) • X.e.map τ := by
  have h1 : Uᵀ * X.E = (X.map τ).E := by rw [mul_E, hd]; rfl
  have h2 : X.P.map τ * Uᵀ * X.P = X.D • (X.P.map τ * Uᵀ) := by
    have : X.P.map τ * Uᵀ * X.P = X.P.map τ * Uᵀ * (X.D • 1 - X.E) := rfl
    rw [this, Matrix.mul_sub, Matrix.mul_assoc _ _ X.E, h1, ← map_P, P_E]; simp
  rw [← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_assoc _ _ Vᵀ, ← transpose_mul, hVU, transpose_one,
    Matrix.mul_one, Matrix.smul_mul, ← map_P, ← map_e, P_e, smul_smul, map_D]
end Gal

end vectorRelationData

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
