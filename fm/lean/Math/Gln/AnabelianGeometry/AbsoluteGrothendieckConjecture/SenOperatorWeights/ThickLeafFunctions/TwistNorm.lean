import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {r : Fin (m + 1) → ℝ}

theorem seriesTwist_expSeries (γ : CC →+* CC) (u y : Fin (m + 1) → CC) :
    tw γ u (ex y : PS m CC) = ex (fun i => u i * γ (y i)) := by
  ext I
  rw [GaussPointLeaf.coeff_seriesTwist, GaussPointLeaf.coeff_expSeries, GaussPointLeaf.coeff_expSeries, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_div₀, map_pow, map_natCast]; ring

theorem norm_coeff_tw (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (u : Fin (m + 1) → CC)
    (hu : ∀ i, ‖u i‖ = 1) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    ‖MvPowerSeries.coeff I (tw γ u f)‖ = ‖MvPowerSeries.coeff I f‖ := by
  rw [GaussPointLeaf.coeff_seriesTwist, norm_mul, norm_prod, hγ]; simp [norm_pow, hu]

theorem gaussLe_seriesTwist (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (u : Fin (m + 1) → CC)
    (hu : ∀ i, ‖u i‖ = 1) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : HasGaussNormLe r (tw γ u g) K := by
  refine ⟨?_, fun I => by rw [norm_coeff_tw γ hγ u hu]; exact hg.2 I⟩
  have h1 := hg.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  simpa only [norm_coeff_tw γ hγ u hu] using h1

theorem HLe_tw {R f : ℕ} {L : LeafModule₂ p CC m h R f} (y : L.Iso) {g : PS m CC} {K : ℝ}
    (hg : HLe L.β r g K) : HLe L.β r (tw (y.γ : CC →+* CC) y.u g) K := by
  classical
  obtain ⟨T, v, rfl, hv⟩ := hg
  let e : (Fin (m + 1) → Fin h → ℤ_[p]) ≃ (Fin (m + 1) → Fin h → ℤ_[p]) :=
    Equiv.piCongrRight fun _ => y.q
  refine ⟨T.map e.toEmbedding, fun b => tw (y.γ : CC →+* CC) y.u (v (e.symm b)), ?_, ?_⟩
  · rw [Finset.sum_map]
    show GaussPointLeaf.seriesTwistRingHom _ _ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, GaussPointLeaf.seriesTwistRingHom_apply, GaussPointLeaf.seriesTwistRingHom_apply, seriesTwist_expSeries]
    have ea : ∀ i, e a i = y.q (a i) := fun i => rfl
    have ex' : (fun i => y.u i * (y.γ : CC →+* CC) (L.β i (a i))) = fun i => L.β i (e.toEmbedding a i) :=
      funext fun i => by rw [Equiv.coe_toEmbedding, ea, y.hq]; rfl
    rw [ex']; simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    exact gaussLe_seriesTwist _ (fun x => y.γ_norm x) _ y.u_norm (hv a ha)

theorem twist_mem_Hl {R f : ℕ} {L : LeafModule₂ p CC m h R f} (y : L.Iso) {g : PS m CC} (hg : g ∈ HolomorphicFunctions L.β r) :
    tw (y.γ : CC →+* CC) y.u g ∈ HolomorphicFunctions L.β r := by
  obtain ⟨K, hK⟩ := hg; exact ⟨K, HLe_tw y hK⟩
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
