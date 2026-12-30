import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem mul_sub_one_mul_self_eq_zero {R V U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] (N : Submodule R V) (io : U →ₗ[R] V)
    (hio : Function.Injective io) (a b : Module.End R U) (A K : Module.End R V)
    (hA : io ∘ₗ a = A ∘ₗ io) (hK : io ∘ₗ b = K ∘ₗ io) (hAN : ∀ y ∈ N, A y ∈ N)
    (hK1 : ∀ x, K x - x ∈ N) (hK0 : ∀ y ∈ N, K y = y) :
    (a * (b - 1)) * (a * (b - 1)) = 0 := by
  have hA' : ∀ u, io (a u) = A (io u) := fun u => LinearMap.congr_fun hA u
  have hK' : ∀ u, io (b u) = K (io u) := fun u => LinearMap.congr_fun hK u
  have hstep : ∀ u, io ((a * (b - 1)) u) = A (K (io u) - io u) := by
    intro u
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
    rw [hA', map_sub, hK']
  refine LinearMap.ext fun u => hio ?_
  rw [Module.End.mul_apply, hstep, hstep, LinearMap.zero_apply, map_zero]
  have hN : A (K (io u) - io u) ∈ N := hAN _ (hK1 _)
  rw [hK0 _ hN, sub_self, map_zero]

theorem trace_mul_eq_trace_of_unipotent {R V U : Type*} [CommRing R] [IsReduced R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] [Module.Free R U] [Module.Finite R U]
    (N : Submodule R V) (io : U →ₗ[R] V)
    (hio : Function.Injective io) (a b : Module.End R U) (A K : Module.End R V)
    (hA : io ∘ₗ a = A ∘ₗ io) (hK : io ∘ₗ b = K ∘ₗ io) (hAN : ∀ y ∈ N, A y ∈ N)
    (hK1 : ∀ x, K x - x ∈ N) (hK0 : ∀ y ∈ N, K y = y) :
    LinearMap.trace R U (a * b) = LinearMap.trace R U a := by
  have hsq := mul_sub_one_mul_self_eq_zero N io hio a b A K hA hK hAN hK1 hK0
  have hnil : IsNilpotent (a * (b - 1)) := ⟨2, by rw [pow_two, hsq]⟩
  have ht : LinearMap.trace R U (a * (b - 1)) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have e : a * b = a * (b - 1) + a := by rw [mul_sub, mul_one, sub_add_cancel]
  rw [e, map_add, ht, zero_add]

end Hzk
end G
end PadicSections
