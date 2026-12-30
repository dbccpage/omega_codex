import Mathlib

open Quaternion

namespace QuaternionAlgebra

section ReducedNorm

variable {R : Type*} [CommRing R] {a b : R}

def reducedNorm₂ (x : ℍ[R, a, b]) : R :=
  x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

def trd (x : ℍ[R, a, b]) : R := 2 * x.re

@[simp] theorem reducedNorm_mk (x₀ x₁ x₂ x₃ : R) :
    reducedNorm₂ (⟨x₀, x₁, x₂, x₃⟩ : ℍ[R, a, b]) = x₀ ^ 2 - a * x₁ ^ 2 - b * x₂ ^ 2 + a * b * x₃ ^ 2 := rfl

@[simp] theorem reducedTrace_mk (x₀ x₁ x₂ x₃ : R) :
    trd (⟨x₀, x₁, x₂, x₃⟩ : ℍ[R, a, b]) = 2 * x₀ := rfl

@[simp] theorem reducedNorm_zero₅ : reducedNorm₂ (0 : ℍ[R, a, b]) = 0 := by simp [reducedNorm₂]
@[simp] theorem reducedNorm_one₂ : reducedNorm₂ (1 : ℍ[R, a, b]) = 1 := by simp [reducedNorm₂]
@[simp] theorem reducedNorm_neg (x : ℍ[R, a, b]) : reducedNorm₂ (-x) = reducedNorm₂ x := by simp [reducedNorm₂]
@[simp] theorem reducedNorm_star (x : ℍ[R, a, b]) : reducedNorm₂ (star x) = reducedNorm₂ x := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x; simp only [star_mk, reducedNorm_mk]; ring
@[simp] theorem reducedNorm_coe (r : R) : reducedNorm₂ ((r : R) : ℍ[R, a, b]) = r ^ 2 := by simp [reducedNorm₂]

theorem mul_star_eq_coe_reducedNorm (x : ℍ[R, a, b]) : x * star x = ((reducedNorm₂ x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_mul_mk, reducedNorm_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

theorem star_mul_eq_coe_reducedNorm (x : ℍ[R, a, b]) : star x * x = ((reducedNorm₂ x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_mul_mk, reducedNorm_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

theorem add_star_eq_coe_reducedTrace (x : ℍ[R, a, b]) : x + star x = ((trd x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_add_mk, reducedTrace_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

end ReducedNorm

end QuaternionAlgebra
