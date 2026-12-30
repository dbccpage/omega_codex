import Mathlib

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem nmQcD_key {G : Type} [AddCommGroup G] (H : AddSubgroup G) (V : Module.End ℤ G) (P : ℤ[X]) (y ζ : G)
    (hP : aeval V P y ∈ H) (hy : P.eval 1 • y - ζ ∈ H) :
    ζ + (-(aeval V (P /ₘ (X - C 1)) y)) - V (-(aeval V (P /ₘ (X - C 1)) y)) ∈ H := by
  set Q := P /ₘ (X - C 1)
  have e : P = C (P.eval 1) + (X - C 1) * Q := by
    have h1 := modByMonic_add_div P (X - C 1)
    rw [modByMonic_X_sub_C_eq_C_eval] at h1
    exact h1.symm
  have h2 : aeval V P y = P.eval 1 • y + (V (aeval V Q y) - aeval V Q y) := by
    conv_lhs => rw [e]
    simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, map_one]
    rw [LinearMap.add_apply, Module.algebraMap_end_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
  have h3 : ζ + (-(aeval V Q y)) - V (-(aeval V Q y)) = aeval V P y - (P.eval 1 • y - ζ) := by
    rw [h2, map_neg]; abel
  rw [h3]; exact H.sub_mem hP hy

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
