import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.ShiftedGrowth

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

theorem growth_vector_multiplication_properties (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.MultiplicationOfParts p := by
  intro hBase _ CC _ _ _ _ _ m h R f L r μ hSt hCond γ v K hK hv
  obtain ⟨hh, U, hD⟩ := hSt
  obtain ⟨hμ, h1, hC⟩ := hCond
  have hr0 : 0 < r 0 := (hD.rg.gen 0).1
  have hr : ∀ i, 0 ≤ r i := fun i => (hD.rg.gen i).1.le
  have hβ := hD.rg.add
  obtain ⟨-, -, -, -, -, -, -, hTh, -⟩ := hBase CC m h R f L r hh U hD
  refine ⟨fun a g K' B hg => ⟨L.W1.smul_mem _ hv.1, fun k => ?_⟩, fun γ' hγ => ⟨hv.1, fun k => ?_⟩,
    fun v' hv' => ⟨L.W1.add_mem hv.1 hv'.1, fun k => ?_⟩, fun P B0 hP => ⟨?_, fun k => ?_⟩⟩
  · exact th_grow L hr hr0 hβ hD.w0 h1 hC γ a k v K hv.2 B g K' hg
  · exact th_Bd_shift L hr hβ hμ.le hK hγ hv.2 k
  · rw [pol_add_right]
    have := classNormLe_add L hr (hv.2 k) (hv'.2 k)
    rwa [max_self] at this
  · exact connectionPolynomial_mem_of_stable L L.W1 (fun ψ hψ => nabla_mem_of_theta_stable L L.W1 hTh hψ) P hv.1
  · rw [pol_comm, mul_assoc]
    refine th_Bd_pol_taylor L hr hβ (γ := γ) (μ := μ) (mul_nonneg hK (pow_nonneg hμ.le k)) (fun j => ?_) P
      (hP γ (Finset.mem_singleton_self γ))
    rw [← connectionPolynomial_mul, ← pow_add]
    convert hv.2 (j + k) using 1
    ring

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
