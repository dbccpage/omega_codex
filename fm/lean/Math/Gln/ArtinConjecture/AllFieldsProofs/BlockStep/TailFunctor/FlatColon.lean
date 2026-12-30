import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.PowerSeriesIdeals

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.AdicTailFunctor

open ArtinAllFields.EF.BlockStep₂ MvPowerSeries

variable {𝔒 : Type} [CommRing 𝔒]

theorem flat_colon {N : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] [Module.Flat (DiscRing₂ 𝔒) N]
    (r : DiscRing₂ 𝔒) {K K' : Ideal (DiscRing₂ 𝔒)} (hKK : ∀ x ∈ K, r * x ∈ K') (hcol : ∀ x, r * x ∈ K' → x ∈ K)
    {n : N} (hn : r • n ∈ K' • (⊤ : Submodule (DiscRing₂ 𝔒) N)) : n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
  let φ : (DiscRing₂ 𝔒 ⧸ K) →ₗ[DiscRing₂ 𝔒] (DiscRing₂ 𝔒 ⧸ K') :=
    Submodule.mapQ K K' (r • LinearMap.id) (fun x hx => by simpa [smul_eq_mul] using hKK x hx)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [LinearMap.mem_ker] at hq
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      have h0 : (Submodule.Quotient.mk (r • x) : DiscRing₂ 𝔒 ⧸ K') = 0 := hq
      rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul] at h0
      exact hcol x h0
  have hψ := Module.Flat.rTensor_preserves_injective_linearMap (M := N) φ hφ
  have hφ1 : φ 1 = Ideal.Quotient.mk K' r := by
    show (Submodule.Quotient.mk (r • (1 : DiscRing₂ 𝔒)) : DiscRing₂ 𝔒 ⧸ K') = _
    rw [smul_eq_mul, mul_one]
    rfl
  have key : (LinearMap.rTensor N φ) ((1 : DiscRing₂ 𝔒 ⧸ K) ⊗ₜ n) = 0 := by
    apply (TensorProduct.quotTensorEquivQuotSMul N K').injective
    rw [map_zero, LinearMap.rTensor_tmul, hφ1, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
      Submodule.Quotient.mk_eq_zero]
    exact hn
  have h1 : (1 : DiscRing₂ 𝔒 ⧸ K) ⊗ₜ[DiscRing₂ 𝔒] n = 0 := hψ (by rw [key, map_zero])
  have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul N K) h1
  rw [← TensorProduct.quotTensorEquivQuotSMul_symm_mk, LinearEquiv.apply_symm_apply, map_zero,
    Submodule.Quotient.mk_eq_zero] at h2
  exact h2

end ArtinAllFieldsProofs.AdicTailFunctor
