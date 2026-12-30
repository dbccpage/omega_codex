import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.WhittakerPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.FunctionalExistence
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup

theorem d3W_holds : ArtinGalois.EllipticWhittakerLocal.D3W := by
  unfold ArtinGalois.EllipticWhittakerLocal.D3W
  intro hDa x D n e ϖ ψ₀ β L σ T hn he hϖ hψ₀ hβ hL hψ hTi hTr hT
  obtain ⟨d, a, ha, hq, hev⟩ := hDa x D n e ϖ ψ₀ β L hn he hϖ hψ₀ hβ hL hψ
  let t : x.G n := ⟨Matrix.diagonal (fun i => (d i : x.K)), Matrix.diagonal (fun i => ((d i)⁻¹ : x.K)),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp⟩
  have hev' : ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 t → L.ρ (cj t u) a = psH D.ψ u • a := fun u hu =>
    hev u.1 u.2 (fun i j => norm_le_of_mem_maximalCompact₂ (g := cj t u) hu i j) (cj t u) rfl
  obtain ⟨P, hPa, hP⟩ := exists_P L hϖ he hL D.ψ t ha hev'
  have hmem : ∀ b, T b ∈ cIndSet L := fun b => hTr ▸ Set.mem_range_self b
  obtain ⟨Λ, hΛ, hval⟩ := exists_whittakerFunctional_of_cosets L hn σ T hmem hT D.ψ t P hP
  have hf : (fun y => CosetSupportedFunction L a (y * t)) ∈ Set.range T := by
    rw [hTr]; exact translate_mem L _ (Fa_mem_cIndSet L a) t
  obtain ⟨v, hv⟩ := hf
  have hsupp : ∀ h, T v h ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, h = k * t⁻¹ := by
    intro h hh
    rw [hv] at hh
    by_cases hz : h * t ∈ CenterMulIntegralPoints x n
    · exact ⟨h * t, hz, by group⟩
    · exact absurd (by simp only [CosetSupportedFunction, if_neg hz]) hh
  have hvt : T v t⁻¹ = a := by
    rw [hv]
    simp only [CosetSupportedFunction, inv_mul_cancel]
    have h1 : (1 : x.G n) ∈ CenterMulIntegralPoints x n := one_mem (ZKs x n)
    rw [if_pos h1, L.one]; rfl
  refine ⟨t, Λ, v, a, P, ⟨d, rfl, hq⟩, hΛ, ?_, hsupp, hvt, hPa, fun u hu hn' => ?_, fun X g hX hg => ?_⟩
  · rw [hval v hsupp, hvt, hPa]
  · have hu0 : (⟨u, hu⟩ : UnitriangularSubgroup₄ x n) ∈ U0 t := mem_maximalCompact_of_integral_of_det_eq_one (g := cj t ⟨u, hu⟩) hn' (det_unipotentConj t ⟨u, hu⟩)
    exact ⟨hev' ⟨u, hu⟩ hu0, hP ⟨u, hu⟩ hu0⟩
  · apply hTi
    funext h
    rw [hT, hv]
    have hk : InCongruenceSubgroup₂ ϖ e (toInt X hX) (t⁻¹ * g * t) := by
      show (t⁻¹ * g * t : x.G n).val = _
      rw [Units.val_mul, Units.val_mul, hg, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc,
        Units.inv_mul, mul_one]
      rfl
    have hkz : t⁻¹ * g * t ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm hϖ (by omega) hk
    have e1 : h * g * t = h * t * (t⁻¹ * g * t) := by group
    show CosetSupportedFunction L a (h * g * t) = CosetSupportedFunction L a (h * t)
    rw [e1]
    unfold CosetSupportedFunction
    by_cases hz : h * t ∈ CenterMulIntegralPoints x n
    · rw [if_pos (centreCompact_mul_mem hz hkz), if_pos hz, rho_mul L hz hkz, rho_deep L hϖ he hL hk]
    · rw [if_neg hz, if_neg]
      intro h2
      have h3 := centreCompact_mul_mem h2 (centreCompact_inv_mem hkz)
      rw [mul_inv_cancel_right] at h3
      exact hz h3

end ArtinGalois.EllipticWhittakerLocal
