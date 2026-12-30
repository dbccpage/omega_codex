import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisCommutant.Part01

noncomputable section

open Classical

namespace PadicSections.G.FinitelyGeneratedSup

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix

theorem fg_sup {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F F' : IntermediateField K Ω}
    (hF : F.FG) (hF' : F'.FG) : (F ⊔ F').FG := by
  obtain ⟨t, rfl⟩ := hF
  obtain ⟨t', rfl⟩ := hF'
  exact ⟨t ∪ t', by rw [Finset.coe_union, IntermediateField.adjoin_union]⟩

theorem fxC (hEo : JacobianGaloisAuxiliaryA) (hMx1 : ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) : PadicSections.G.Statements₂.FxC := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ ζ n _ ι₀ Ψ hl hζ hTl r E z hGc e he
  have hone : ∀ a ∈ MatricesOfMapsWithAdjoint k ι₀ ι₀, ∃ F : IntermediateField K Ω, F.FG ∧
      ∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), Fix F σ → GlS ι₀ σ g → a * g = g * a := by
    rintro a ⟨u, ⟨u', hAd⟩, hMx⟩
    obtain ⟨F, hFfg, hF⟩ := hEo p K k Ω hp hU h T hT h T hT r E z hGc u hAd.1
    refine ⟨F, hFfg, fun σ g hσ hg => ?_⟩
    have hG := PadicSections.G.GaloisCommutantPart01.fxG p K k Ω hp hU h T hT l n ι₀ σ g hg
    let ψ : ι₀.range →+ ThetaQuotientGroup T :=
      { toFun := fun y => act T σ y
        map_zero' := by
          have := hG 0
          simpa using this
        map_add' := by
          rintro ⟨_, x1, rfl⟩ ⟨_, x2, rfl⟩
          show act T σ (ι₀ x1 + ι₀ x2) = act T σ (ι₀ x1) + act T σ (ι₀ x2)
          rw [← map_add, hG, hG, hG, Matrix.mulVec_add, map_add] }
    have hψ : ∀ x, ψ ⟨ι₀ x, x, rfl⟩ = ι₀ (g *ᵥ x) := fun x => hG x
    obtain ⟨⟨M, hM, huniq⟩, -⟩ := hMx1 (ThetaQuotientGroup T) (ThetaQuotientGroup T) l n n ι₀ ι₀ (u.comp ψ) hTl.1 hTl.1 hTl.2.1
    have h1 : ∀ x, (u.comp ψ) ⟨ι₀ x, x, rfl⟩ = ι₀ ((a * g) *ᵥ x) := by
      intro x
      rw [AddMonoidHom.comp_apply, hψ, hMx, Matrix.mulVec_mulVec]
    have h2 : ∀ x, (u.comp ψ) ⟨ι₀ x, x, rfl⟩ = ι₀ ((g * a) *ᵥ x) := by
      intro x
      show u (act T σ (ι₀ x)) = _
      rw [hF σ hσ, hMx, hG, Matrix.mulVec_mulVec]
    exact (huniq _ h1).trans (huniq _ h2).symm
  obtain ⟨s, hs, hes⟩ := Submodule.mem_span_finite_of_mem_span he
  have hall : ∀ s' : Finset (Matrix n n ℚ_[l]), (s' : Set (Matrix n n ℚ_[l])) ⊆ MatricesOfMapsWithAdjoint k ι₀ ι₀ →
      ∃ F : IntermediateField K Ω, F.FG ∧ ∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), Fix F σ →
        GlS ι₀ σ g → ∀ a ∈ s', a * g = g * a := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => exact fun _ => ⟨⊥, ⟨∅, by simp⟩, fun _ _ _ _ a ha => absurd ha (Finset.notMem_empty a)⟩
    | insert b s' hb ih =>
      intro hsub
      rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
      obtain ⟨F, hFfg, hF⟩ := ih hsub.2
      obtain ⟨F', hF'fg, hF'⟩ := hone b hsub.1
      refine ⟨F ⊔ F', fg_sup hFfg hF'fg, fun σ g hσ hg a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hF' σ g (fun c hc => hσ c (le_sup_right (a := F) hc)) hg
      · exact hF σ g (fun c hc => hσ c (le_sup_left (b := F') hc)) hg a ha
  obtain ⟨F₃, hF₃fg, hF₃⟩ := hall s hs
  clear he hall hone
  refine ⟨F₃, hF₃fg, fun σ g hσ hg => ?_⟩
  induction hes using Submodule.span_induction with
  | mem x hx => exact hF₃ σ g hσ hg x hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

end PadicSections.G.FinitelyGeneratedSup
