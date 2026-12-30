import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.FiniteModuleMaximalIdealPower
open TensorProduct

theorem exists_pow_kill {R N : Type} [CommRing R] [IsLocalRing R] [AddCommGroup N] [Module R N] [Finite N] :
    ∃ k : ℕ, ∀ r ∈ IsLocalRing.maximalIdeal R ^ k, ∀ z : N, r • z = 0 := by
  classical
  let f : ℕ →o (Submodule R N)ᵒᵈ :=
    ⟨fun k => OrderDual.toDual ((IsLocalRing.maximalIdeal R ^ k) • (⊤ : Submodule R N)),
      fun a b h => OrderDual.toDual_le_toDual.2 (Submodule.smul_mono_left (Ideal.pow_le_pow_right h))⟩
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes f
  have hQ : (IsLocalRing.maximalIdeal R ^ k) • (⊤ : Submodule R N) = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
    · exact Submodule.fg_def.2 ⟨_, Set.toFinite _, Submodule.span_eq _⟩
    · have h1 : (IsLocalRing.maximalIdeal R ^ k) • (⊤ : Submodule R N) =
          (IsLocalRing.maximalIdeal R ^ (k + 1)) • (⊤ : Submodule R N) :=
        congrArg OrderDual.ofDual (hk (k + 1) (Nat.le_succ k))
      refine le_of_eq ?_
      rw [← Submodule.mul_smul, ← pow_succ']
      exact h1
    · exact IsLocalRing.maximalIdeal_le_jacobson ⊥
  refine ⟨k, fun r hr z => ?_⟩
  have : r • z ∈ (IsLocalRing.maximalIdeal R ^ k) • (⊤ : Submodule R N) := Submodule.smul_mem_smul hr Submodule.mem_top
  rwa [hQ, Submodule.mem_bot] at this

theorem tmul_eq_zero_of_mem {R L N : Type} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
    (I : Ideal R) (z : N) (hz : ∀ r ∈ I, r • z = 0) {y : L} (hy : y ∈ I • (⊤ : Submodule R L)) : y ⊗ₜ[R] z = 0 := by
  refine Submodule.smul_induction_on (p := fun y : L => y ⊗ₜ[R] z = 0) hy ?_ ?_
  · intro r hr b _
    rw [TensorProduct.smul_tmul, hz r hr, TensorProduct.tmul_zero]
  · intro x y hx hy
    rw [TensorProduct.add_tmul, hx, hy, add_zero]

theorem mul_mem_smul_top {R B : Type} [CommRing R] [Ring B] [Algebra R B] (I : Ideal R) {y : B}
    (hy : y ∈ I • (⊤ : Submodule R B)) (a b : B) : a * y * b ∈ I • (⊤ : Submodule R B) := by
  refine Submodule.smul_induction_on (p := fun y : B => a * y * b ∈ I • (⊤ : Submodule R B)) hy ?_ ?_
  · intro r hr c _
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro x y hx hy
    rw [mul_add, add_mul]; exact add_mem hx hy

end ArtinAllFieldsProofs.FiniteModuleMaximalIdealPower
