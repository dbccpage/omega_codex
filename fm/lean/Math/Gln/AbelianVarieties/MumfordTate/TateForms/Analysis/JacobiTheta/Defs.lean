import Mathlib

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG

def jt (a u τ : ℂ) (n : ℤ) : ℂ := exp (2 * π * I * (n + a) * u + π * I * (n + a) ^ 2 * τ)
def ThetaCharDeriv (k : ℕ) (a u τ : ℂ) : ℂ := ∑' n : ℤ, (2 * π * I * (n + a)) ^ k * jt a u τ n

end MumfordTateTateForms.LG
