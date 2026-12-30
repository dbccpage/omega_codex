import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.TensorMap

namespace PadicSections
namespace G
namespace TwistedFrobeniusPeriodic

open scoped TensorProduct

theorem iter_add {T : Type} [CommRing T] (g : T →+* T) (n : ℕ) (a b : T) :
    g^[n] (a + b) = g^[n] a + g^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem orbit_finite {T : Type} (g : T → T) (z : T) (N : ℕ) (hN : 1 ≤ N) (hz : g^[N] z = z) :
    {y : T | ∃ m : ℕ, g^[m] z = y}.Finite := by
  have hp : Function.IsPeriodicPt g N z := hz
  refine ((Set.finite_Iio N).image fun i => g^[i] z).subset ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨m % N, Nat.mod_lt _ hN, hp.iterate_mod_apply m⟩

variable {c k E₁ : Type} [Field c] [Field k] [Field E₁] [Algebra c k] [Algebra c E₁]

theorem iter_tmul (σc : c →+* c) (φ : k →+* k) (σ : E₁ →+* E₁)
    (hφ : ∀ r, φ (algebraMap c k r) = algebraMap c k (σc r))
    (hσ : ∀ r, σ (algebraMap c E₁ r) = algebraMap c E₁ (σc r)) (m : ℕ) (x : k) (y : E₁) :
    (TensorFrobeniusTwist.twistedTensorMap σc φ σ hφ hσ)^[m] (x ⊗ₜ y) = φ^[m] x ⊗ₜ σ^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, TensorFrobeniusTwist.twistedTensorMap_tmul,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem periodic (σc : c →+* c) (φ : k →+* k) (σ : E₁ →+* E₁)
    (hφ : ∀ r, φ (algebraMap c k r) = algebraMap c k (σc r))
    (hσ : ∀ r, σ (algebraMap c E₁ r) = algebraMap c E₁ (σc r))
    (hx : ∀ x : k, ∃ N, 1 ≤ N ∧ φ^[N] x = x) (o : ℕ) (ho : 1 ≤ o) (hy : ∀ y : E₁, σ^[o] y = y)
    (z : k ⊗[c] E₁) : ∃ N, 1 ≤ N ∧ (TensorFrobeniusTwist.twistedTensorMap σc φ σ hφ hσ)^[N] z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, le_rfl, map_zero _⟩
  | tmul x y =>
    obtain ⟨N, hN, hNx⟩ := hx x
    refine ⟨N * o, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [iter_tmul]
    have h1 : Function.IsPeriodicPt φ N x := hNx
    have h2 : Function.IsPeriodicPt σ o y := hy y
    rw [h1.mul_const o, h2.const_mul N]
  | add z w hz hw =>
    obtain ⟨N, hN, hNz⟩ := hz
    obtain ⟨M, hM, hMw⟩ := hw
    refine ⟨N * M, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    have h1 : Function.IsPeriodicPt (TensorFrobeniusTwist.twistedTensorMap σc φ σ hφ hσ) N z := hNz
    have h2 : Function.IsPeriodicPt (TensorFrobeniusTwist.twistedTensorMap σc φ σ hφ hσ) M w := hMw
    rw [iter_add, h1.mul_const M, h2.const_mul N]

end TwistedFrobeniusPeriodic
end G
end PadicSections
