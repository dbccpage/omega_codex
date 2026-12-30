import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.DescentToSaturation

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial Classical

variable (X : FrobeniusLevelData)

theorem finsum_subtype_eq_sum_ite [Fintype X.LevelGaloisGroup] {β : Type} [AddCommMonoid β] (F : X.LevelGaloisGroup → β) :
    ∑ᶠ δ : X.DeP, F δ = ∑ δ : X.LevelGaloisGroup, if δ ∈ X.DeP then F δ else 0 := by
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (· ∈ X.DeP)) (by simp) F).symm

theorem galoisSumAction_apply [Fintype X.LevelGaloisGroup] {n : ℕ} (i : X.DeP → Fin n → X.Wk) (a : X.A) (c : Fin n) :
    X.galoisSumAction i a c = ∑ δ : X.LevelGaloisGroup, if h : δ ∈ X.DeP then
      X.act δ a * algebraMap X.Wk X.A (i ⟨δ, h⟩ c) else 0 := by
  unfold galoisSumAction
  rw [finsum_eq_sum_of_fintype]
  conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype (fun δ => δ ∈ X.DeP)]
  have h0 : ∑ x : {δ // ¬ δ ∈ X.DeP}, (if h : (x : X.LevelGaloisGroup) ∈ X.DeP then
      X.act x a * algebraMap X.Wk X.A (i ⟨x, h⟩ c) else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => dif_neg x.2)
  rw [h0, add_zero]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [dif_pos x.2]

theorem galoisSumAction_mem_polynomialSaturation (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] (n0 : ℕ) (x0 : Fin X.t → ℕ)
    (hG : X.Good n0 x0) {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M)
    (v : Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.Wk)
    (hv : (fun k => algebraMap X.Wk (X.LocalizationAtP hX) (v k)) ∈ X.GaloisOrbitSpan hX (X.PolynomialSaturation M hM))
    (hsupp : ∀ i j, v i ≠ 0 → v j ≠ 0 → X.ConjugateUnitInv hX x0 n i = X.ConjugateUnitInv hX x0 n j)
    (a : X.A) :
    X.galoisSumAction (fun (δ : X.DeP) c => v ((X.ProdIndexEquiv n).symm ((δ : X.LevelGaloisGroup)⁻¹, c))) a ∈
      X.PolynomialSaturation M hM := by
  by_cases h0 : ∀ δ : X.LevelGaloisGroup, δ ∈ X.DeP → ∀ c, v ((X.ProdIndexEquiv n).symm (δ⁻¹, c)) = 0
  · have : X.galoisSumAction (fun (δ : X.DeP) c => v ((X.ProdIndexEquiv n).symm ((δ : X.LevelGaloisGroup)⁻¹, c))) a = 0 := by
      funext c
      rw [galoisSumAction_apply, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro δ _
      split_ifs with h
      · rw [h0 δ h c, map_zero, mul_zero]
      · rfl
    rw [this]
    exact Submodule.zero_mem _
  push Not at h0
  obtain ⟨δ0, hδ0, c0, hv0⟩ := h0
  have hs : ∀ de c, v ((X.ProdIndexEquiv n).symm (de, c)) ≠ 0 → de ∈ X.DeP := by
    intro de c hne
    have h1 := hsupp _ _ hne hv0
    simp only [ConjugateUnitInv, Equiv.apply_symm_apply, inv_inj] at h1
    have h2 := congrArg Units.val h1
    simp only [IsUnit.unit_spec] at h2
    have h3 := algebraMap_localizationAtP_injective X hX h2
    rw [act_twistUnit_of_mem X hX n0 x0 hG _ (scalingGalois_inv_mem X δ0 hδ0)] at h3
    exact mem_scalingGalois_of_act_twistUnit_eq X hX n0 x0 hG de h3
  apply mem_polynomialSaturation_of_mem_galoisOrbitSpan X hX M hM
  have hw : (∑ γ : X.LevelGaloisGroup, X.GaloisPermAction hX γ (algebraMap X.A (X.LocalizationAtP hX) a •
      fun k => algebraMap X.Wk (X.LocalizationAtP hX) (v k))) ∈ X.GaloisOrbitSpan hX (X.PolynomialSaturation M hM) :=
    Submodule.sum_mem _ (fun γ _ => galoisPermAction_mem X hX _ γ _ (Submodule.smul_mem _ _ hv))
  convert hw using 1
  funext k
  obtain ⟨⟨de, c⟩, rfl⟩ : ∃ p, k = (X.ProdIndexEquiv n).symm p := ⟨X.ProdIndexEquiv n k, by simp⟩
  simp only [GaloisOrbitVector, GaloisPermAction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Equiv.apply_symm_apply]
  rw [galoisSumAction_apply]
  have e1 : (∑ δ : X.LevelGaloisGroup, if h : δ ∈ X.DeP then X.act δ a * algebraMap X.Wk X.A
      (v ((X.ProdIndexEquiv n).symm (((⟨δ, h⟩ : X.DeP) : X.LevelGaloisGroup)⁻¹, c))) else 0) =
      ∑ δ : X.LevelGaloisGroup, X.act δ a * algebraMap X.Wk X.A (v ((X.ProdIndexEquiv n).symm (δ⁻¹, c))) := by
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    by_cases h : δ ∈ X.DeP
    · rw [dif_pos h]
    · rw [dif_neg h]
      have : v ((X.ProdIndexEquiv n).symm (δ⁻¹, c)) = 0 := by
        by_contra hne
        apply h
        have := scalingGalois_inv_mem X _ (hs _ _ hne)
        rwa [inv_inv] at this
      rw [this, map_zero, mul_zero]
  rw [e1, map_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft de) _ _ (fun δ => ?_)
  simp only [Equiv.coe_mulLeft, map_mul, AlgEquiv.commutes, localizedGaloisAction_alg, localizedGaloisAction_algebraMap_Wk,
    AlgEquiv.mul_apply]
  rw [← IsScalarTower.algebraMap_apply]
  simp [mul_inv_rev, mul_assoc]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
