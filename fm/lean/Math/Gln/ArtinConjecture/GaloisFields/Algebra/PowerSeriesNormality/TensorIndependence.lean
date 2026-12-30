import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat
open TensorProduct

theorem bside_pre {S S' T : Type} [CommRing S] [CommRing S'] [IsDomain S'] [CommRing T]
    [Algebra S T] [Algebra S S'] [Module.Flat S S'] (hinj : Function.Injective (algebraMap S S'))
    {n : ℕ} (e : Fin n → T) (s0 : S) (C : T → Fin n → S)
    (hs0 : s0 ≠ 0) (htf : ∀ t : T, s0 • t = 0 → t = 0)
    (hC : ∀ t, s0 • t = ∑ k, C t k • e k) (hli : ∀ a : Fin n → S, (∑ k, a k • e k) = 0 → a = 0) :
    (∀ s' : S', s' ≠ 0 → ((1 : T) ⊗ₜ[S] s') ∈ nonZeroDivisors (T ⊗[S] S')) ∧
    (∀ a : Fin n → S', (∑ k, e k ⊗ₜ[S] a k) = 0 → a = 0) := by
  classical
  have hCadd : ∀ t t', C (t + t') = C t + C t' := by
    intro t t'
    refine sub_eq_zero.1 (hli _ ?_)
    simp only [Pi.sub_apply, Pi.add_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← hC, smul_add, sub_self]
  have hCsmul : ∀ (a : S) t, C (a • t) = a • C t := by
    intro a t
    refine sub_eq_zero.1 (hli _ ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, ← hC, smul_assoc,
      ← Finset.smul_sum, smul_comm s0 a, sub_self]
  have hCe : ∀ i, C (e i) = s0 • Pi.single i 1 := by
    intro i
    refine sub_eq_zero.1 (hli _ ?_)
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← hC, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, sub_self]
  let E : T →ₗ[S] (Fin n → S) := { toFun := C, map_add' := hCadd, map_smul' := hCsmul }
  have hEinj : Function.Injective E := by
    intro t t' h
    have h1 : s0 • (t - t') = 0 := by
      rw [smul_sub, hC t, hC t']
      change ∑ k, E t k • e k - ∑ k, E t' k • e k = 0
      rw [h, sub_self]
    exact sub_eq_zero.1 (htf _ h1)
  let Θ : T ⊗[S] S' →ₗ[S] (Fin n → S') :=
    (Algebra.TensorProduct.piScalarRight S S S' (Fin n)).toLinearMap ∘ₗ
      (TensorProduct.comm S (Fin n → S) S').toLinearMap ∘ₗ (E.rTensor S')
  have hΘ : ∀ t a i, Θ (t ⊗ₜ a) i = C t i • a := by
    intro t a i
    simp [Θ, E]
  have hΘinj : Function.Injective Θ := by
    refine (Algebra.TensorProduct.piScalarRight S S S' (Fin n)).injective.comp
      ((TensorProduct.comm S (Fin n → S) S').injective.comp ?_)
    exact Module.Flat.rTensor_preserves_injective_linearMap E hEinj
  have hΘmul : ∀ (s' : S') (b : T ⊗[S] S'), Θ (((1 : T) ⊗ₜ[S] s') * b) = s' • Θ b := by
    intro s' b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul t a =>
      funext i
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hΘ, Pi.smul_apply, hΘ, smul_eq_mul, mul_smul_comm]
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, smul_add]
  refine ⟨fun s' hs' => ?_, fun a ha => ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    have h1 : Θ (((1 : T) ⊗ₜ[S] s') * x) = 0 := by rw [mul_comm, hx, map_zero]
    rw [hΘmul] at h1
    apply hΘinj
    rw [map_zero]
    funext i
    have := congrFun h1 i
    rw [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hs'
  · have h1 := congrArg Θ ha
    rw [map_zero, map_sum] at h1
    funext k
    have h2 := congrFun h1 k
    simp only [Finset.sum_apply, hΘ, hCe, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] at h2
    rw [Algebra.smul_def] at h2
    have hs0' : algebraMap S S' s0 ≠ 0 := fun h0 => hs0 (hinj (by rw [h0, map_zero]))
    exact (mul_eq_zero.1 h2).resolve_left hs0'

end ArtinGaloisProofs.PowerSeriesExtensionFlat
