import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.TateModuleMaps
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.TateModuleMatrix

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotC4

open PadicSections.B PadicSections.H.YFixQuotC PadicSections.H.YFixQuotC2 PadicSections.H.YFixQuotC3 Matrix

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY] {σ : ConstantPreservingAut₃ K FY} {h : ℕ} (H : Hyp (F' := F') σ h)
  {p : ℕ} [Fact p.Prime] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (φ : TateMod K FY p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ)
  (ψ : TateMod K F' p ≃+ (ι' → ℤ_[p])) (hψ : IsTateBasis p ψ)

def tatePullbackMatrix : Matrix ι ι' ℤ_[p] := mat ψ φ (tateModuleMap p (pbP H))

def tatePushforwardMatrix : Matrix ι' ι ℤ_[p] := mat φ ψ (tateModuleMap p (picZeroPushforward H))

include hφ hψ

theorem U_spec (y : TateMod K F' p) : φ (tateModuleMap p (pbP H) y) = tatePullbackMatrix H φ ψ *ᵥ ψ y :=
  mat_spec ψ hψ φ hφ _ (tateModuleMap_level_eq_zero p _) y

theorem W_spec (x : TateMod K FY p) : ψ (tateModuleMap p (picZeroPushforward H) x) = tatePushforwardMatrix H φ ψ *ᵥ φ x :=
  mat_spec φ hφ ψ hψ _ (tateModuleMap_level_eq_zero p _) x

theorem pushforward_pullback_mulVec (v : ι' → ℤ_[p]) : tatePushforwardMatrix H φ ψ *ᵥ (tatePullbackMatrix H φ ψ *ᵥ v) = (h : ℤ_[p]) • v := by
  obtain ⟨y, rfl⟩ := ψ.surjective v
  rw [← U_spec H φ hφ ψ hψ, ← W_spec H φ hφ ψ hψ, tateModule_pushforward_pullback_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

omit hψ in
theorem iter_spec (M : Matrix ι ι ℤ_[p]) (hM : ActsBy p φ σ M) (x : TateMod K FY p) (i : ℕ) :
    φ ((⇑(TateMod.push p σ))^[i] x) = (M ^ i) *ᵥ φ x := by
  induction i with
  | zero => rw [Function.iterate_zero, id, pow_zero, one_mulVec]
  | succ i ih => rw [Function.iterate_succ_apply', hM, ih, mulVec_mulVec, pow_succ']

theorem pullback_pushforward_mulVec (M : Matrix ι ι ℤ_[p]) (hM : ActsBy p φ σ M) (v : ι → ℤ_[p]) :
    tatePullbackMatrix H φ ψ *ᵥ (tatePushforwardMatrix H φ ψ *ᵥ v) = ∑ i ∈ Finset.range h, (M ^ i) *ᵥ v := by
  obtain ⟨x, rfl⟩ := φ.surjective v
  rw [← W_spec H φ hφ ψ hψ, ← U_spec H φ hφ ψ hψ, tateModule_pullback_pushforward_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => iter_spec φ hφ M hM x i

theorem mulVec_tatePullbackMatrix_mulVec (M : Matrix ι ι ℤ_[p]) (hM : ActsBy p φ σ M) (v : ι' → ℤ_[p]) :
    M *ᵥ (tatePullbackMatrix H φ ψ *ᵥ v) = tatePullbackMatrix H φ ψ *ᵥ v := by
  obtain ⟨y, rfl⟩ := ψ.surjective v
  rw [← U_spec H φ hφ ψ hψ, ← hM, push_tateModuleMap_pullback]

end YFixQuotC4
end H
end PadicSections
