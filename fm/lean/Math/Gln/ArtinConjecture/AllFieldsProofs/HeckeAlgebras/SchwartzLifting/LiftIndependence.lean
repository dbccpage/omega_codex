import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftIndependenceStatements
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

theorem liftIndepOfCompactSet_holds : ArtinAllFieldsProofs.P3_11.LiftIndepOfCompactSet := by
  unfold ArtinAllFieldsProofs.P3_11.LiftIndepOfCompactSet
  intro hs G _ _ _ _ p _ O V M _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell hyp _ Ω Ω' hΩ hΩ' hsub φ hφ hsupp
  have hsupp' : ∀ x, φ x ≠ 0 → x ∈ Ω' * (N : Set G) := fun x hx =>
    Set.mul_subset_mul_right hsub (hsupp x hx)
  have hC : IsCompact ((N : Set G) ∩ (Ω⁻¹ * Ω')) := (hΩ.inv.mul hΩ').inter_left hyp.closedN
  have hJnhds : (J : Set G) ∈ 𝓝 (1 : G) := hyp.openJ.mem_nhds J.one_mem
  filter_upwards [hs p N J Jm J0 t σ hJm hJ0 lam v ell hyp Ω hΩ φ hφ hsupp,
    hs p N J Jm J0 t σ hJm hJ0 lam v ell hyp Ω' hΩ' φ hφ hsupp',
    hyp.contrN _ Set.inter_subset_left hC (J : Set G) hJnhds] with l h1 h2 hn
  funext x
  by_cases hx : ∃ ω ∈ Ω, ∃ j ∈ J, x = ω * t ^ l * j
  · obtain ⟨ω, hω, j, hj, rfl⟩ := hx
    exact (h1.1 ω hω ⟨j, hj⟩).trans (h2.1 ω (hsub hω) ⟨j, hj⟩).symm
  · have h0 : SchwartzLifting.s J σ v t l Ω φ x = 0 := by
      unfold SchwartzLifting.s
      exact dif_neg hx
    rw [h0]
    by_cases hx' : ∃ ω ∈ Ω', ∃ j ∈ J, x = ω * t ^ l * j
    · obtain ⟨ω', hω', j, hj, rfl⟩ := hx'
      refine Eq.symm ((h2.1 ω' hω' ⟨j, hj⟩).trans ?_)
      by_cases hz : φ ω' = 0
      · rw [hz, TensorProduct.tmul_zero, map_zero]
      · exfalso
        obtain ⟨ω, hω, n, hnN, rfl⟩ := Set.mem_mul.1 (hsupp ω' hz)
        have hnC : n ∈ (N : Set G) ∩ (Ω⁻¹ * Ω') :=
          ⟨hnN, Set.mem_mul.2 ⟨ω⁻¹, Set.inv_mem_inv.2 hω, ω * n, hω', by group⟩⟩
        exact hx ⟨ω, hω, (t ^ l)⁻¹ * n * t ^ l * j, J.mul_mem (hn n hnC) hj, by group⟩
    · symm
      unfold SchwartzLifting.s
      exact dif_neg hx'

end ArtinAllFieldsProofs.P3_11
