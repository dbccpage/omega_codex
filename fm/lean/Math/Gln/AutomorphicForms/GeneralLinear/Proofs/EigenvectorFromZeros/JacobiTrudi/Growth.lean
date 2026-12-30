import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.JacobiTrudi.RecurrentSequences

open Polynomial Module

namespace GeneralLinearForms.Proofs₂.JacobiTrudiGrowth

theorem main : GeneralLinearForms.EigenvectorFromZeros.RecurrentVectorSequenceGrowth := by
  intro J E _ _ _ T ρ₀ ρ h0 h1 hT hc hj x hx l
  haveI := fin J T hT
  have he : ∀ b, (S J T).HasEigenvalue b → ‖b‖ ≤ ρ₀ := by
    intro b hb
    obtain ⟨v, hv⟩ := hb.exists_hasEigenvector
    have hs : ∀ n, v.1 (n + 1) = b • v.1 n := fun n =>
      congrFun (congrArg Subtype.val hv.apply_eq_smul) n
    have hp : ∀ n, v.1 n = b ^ n • v.1 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [hs, ih, smul_smul, pow_succ']
    have hv0 : v.1 0 ≠ 0 := fun h => hv.2 (Subtype.ext (funext fun n => by rw [hp n, h, smul_zero]; rfl))
    let D : End ℂ E := ∑ i ∈ Finset.range (J + 1), ((-1 : ℂ) ^ i * b ^ (J - i)) • T i
    have hD : ∀ y, D y = ∑ i ∈ Finset.range (J + 1), ((-1 : ℂ) ^ i * b ^ (J - i)) • T i y := by
      intro y; simp [D, LinearMap.sum_apply]
    have hDv : D (v.1 0) = 0 := by
      rw [hD, ← v.2 0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp (0 + J - i), map_smul, smul_smul, zero_add]
    have hcD : ∀ j, Commute (T j) D := fun j =>
      Commute.sum_right _ _ _ fun i _ => (hc j i).smul_right _
    obtain ⟨ψ, hψ, hψ0, hψe⟩ := GeneralLinearForms.Proofs₂.CommutingJointEigenvectors.joint (Set.range T)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hc i j) _ (LinearMap.ker D) rfl
      (fun hb => hv0 ((Submodule.mem_bot ℂ).mp (hb ▸ (LinearMap.mem_ker.mpr hDv))))
      (by
        rintro _ ⟨j, rfl⟩ y hy
        rw [LinearMap.mem_ker] at hy ⊢
        have : D (T j y) = T j (D y) := congrArg (fun f : End ℂ E => f y) (hcD j).eq.symm
        rw [this, hy, map_zero])
    choose τ hτ using fun i => hψe (T i) ⟨i, rfl⟩
    refine hj ψ hψ0 τ (fun i _ => hτ i) b ?_
    have h2 := LinearMap.mem_ker.mp hψ
    rw [hD] at h2
    simp_rw [hτ, smul_smul] at h2
    rw [← Finset.sum_smul] at h2
    rcases smul_eq_zero.mp h2 with h3 | h3
    · rw [← h3]; exact Finset.sum_congr rfl fun i _ => by ring
    · exact absurd h3 hψ0
  let L : AlternatingRecurrentSequences J T →ₗ[ℂ] ℂ := l ∘ₗ (LinearMap.proj 0) ∘ₗ (AlternatingRecurrentSequences J T).subtype
  obtain ⟨K, hK⟩ := exists_norm_apply_pow_le_of_eigenvalue_le (S J T) ρ₀ ρ h0 h1 he L ⟨x, hx⟩
  refine ⟨K, fun n => ?_⟩
  have := hK n
  have h4 : L (((S J T) ^ n) ⟨x, hx⟩) = l (x n) := by
    show l ((((S J T) ^ n) ⟨x, hx⟩).1 0) = _
    rw [S_pow, zero_add]
  rwa [h4] at this

end GeneralLinearForms.Proofs₂.JacobiTrudiGrowth
