import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem joinSecondImplication_holds : joinSecondImplication := by
  intro hFreeFundamentalGroup hAV hyp186 j π b γ δ σ τ t F e hLk hsurj hτ hEL hc0
  obtain ⟨c, hc, hF⟩ := hc0
  obtain ⟨hStd, J, x, π0, hJ, hπ0, ε, hε, hπε⟩ := hLk
  obtain ⟨a0, ha0⟩ := hAV.2.2.2.2.2.2.1 σ
  have hτJ : ∀ c1 : Qb, τ (j c1) = J (a0 c1) := by
    intro c1
    rw [ha0 c1, hJ.1 (σ c1), hτ c1]
  obtain ⟨c', hc', hE⟩ := hyp186 j J _ x π0 τ t F a0 hJ hπ0 hEL hτJ
  have htb : t b = b := by
    apply Subtype.ext
    rw [hEL.2.1 b, hStd.1]
    simp only [map_div₀, map_one, map_ofNat]
  have hFε : F ε ∈ P b (t x) := by
    have h1 := (hEL.2.2 b x ε hε).1
    rwa [htb] at h1
  have hk : ε⁻¹ * c'⁻¹ * F ε * c ∈ P b b :=
    P.mul (P.mul (P.mul (P.inv hε) (P.inv hc')) hFε) hc
  have hB := hFreeFundamentalGroup.2 b γ δ hStd
  obtain ⟨k', -, hk'⟩ := hB.surjOn hk
  have key : ∀ g g' : GeometricGaloisGroup₂, g'.1 = a0 * g.1 * a0⁻¹ → π g' = k' * e (π g) * k'⁻¹ := by
    intro g g' hg
    have h1 := hE g g' hg
    rw [hπε, hπε, map_mul, map_mul, map_inv, hF] at h1
    apply hB.injOn (Set.mem_univ _) (Set.mem_univ _)
    rw [map_mul, map_mul, map_inv, hk']
    calc ev (cls γ) (cls δ) (π g')
        = ε⁻¹ * c'⁻¹ * (c' * (ε * ev (cls γ) (cls δ) (π g') * ε⁻¹) * c'⁻¹) * c' * ε := by group
      _ = ε⁻¹ * c'⁻¹ * F ε * c * ev (cls γ) (cls δ) (e (π g)) * (ε⁻¹ * c'⁻¹ * F ε * c)⁻¹ := by
        rw [← h1]; group
  obtain ⟨h, hh⟩ := hsurj k'⁻¹
  have hfix : ∀ c1 : Qb, h.1 c1 = c1 := h.2
  refine ⟨h.1 * a0, fun c1 => ?_, fun g g' hg => ?_⟩
  · rw [AlgEquiv.mul_apply, ha0 c1, hfix]
  · have hg2 : ((h⁻¹ * g' * h : GeometricGaloisGroup₂) : RatFuncAbsoluteGaloisGroup) = a0 * g.1 * a0⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hg]; group
    have hgg : g' = h * (h⁻¹ * g' * h) * h⁻¹ := by group
    rw [hgg, map_mul, map_mul, map_inv, key g _ hg2, hh]
    group

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
