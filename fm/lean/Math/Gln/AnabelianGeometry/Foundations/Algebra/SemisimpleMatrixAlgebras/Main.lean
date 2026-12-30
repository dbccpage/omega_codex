import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.TraceForm.ModuleProjection
import Gln.AnabelianGeometry.Foundations.Algebra.SemisimpleMatrixAlgebras.EquivariantProjection

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.G.MatrixDensityViaProjection Matrix

theorem semisimpleAlgebraCase_holds : SemisimpleAlgebraCase := by
  intro F _ _ n _ _ E ε u hfin hss hε hεε hu h𝒜
  obtain ⟨𝒜, h𝒜s, hrange⟩ := h𝒜
  obtain ⟨π, hπs, hπE, hπ1⟩ := PadicSections.G.EquivariantProjection₂.exists_equivariant_projection_onto_span F n E hfin hss
  have hεu : ε * u = 0 := by
    calc ε * u = ε * ((1 - ε) * u * ε) := by rw [hu]
      _ = 0 := by rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hεε, sub_self, zero_mul, zero_mul]
  have huε : u * ε = u := by
    calc u * ε = (1 - ε) * u * ε * ε := by rw [hu]
      _ = u := by rw [mul_assoc, hεε, hu]
  have huu : u * u = 0 := by
    calc u * u = u * ε * u := by rw [huε]
      _ = 0 := by rw [mul_assoc, hεu, mul_zero]
  have hfε : (ε + u) * ε = ε + u := by rw [add_mul, hεε, huε]
  have hεf : ε * (ε + u) = ε := by rw [mul_add, hεε, hεu, add_zero]
  have hff : (ε + u) * (ε + u) = ε + u := by
    rw [mul_add, hfε, add_mul (ε) u u, hεu, huu, add_zero, add_zero]
  have hεS : ε ∈ Submodule.span F (E : Set (Matrix n n F)) := Submodule.subset_span hε
  have hcomm : ∀ c : Matrix n n F, (∀ a ∈ E, c * a = a * c) → c * (ε + u) = (ε + u) * c := by
    intro c hc
    have hcB : ∀ b ∈ Submodule.span F (E : Set (Matrix n n F)), c * b = b * c := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem x hx => exact hc x hx
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
      | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
    have hR : ∀ v, c *ᵥ ((ε + u) *ᵥ v) ∈ LinearMap.range (ε + u).mulVecLin := by
      have hle : (⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin) ≤
          (⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin).comap c.mulVecLin := by
        refine iSup₂_le fun a ha => ?_
        rintro _ ⟨v, rfl⟩
        rw [Submodule.mem_comap]
        show c *ᵥ (a *ᵥ v) ∈ (⨆ b ∈ 𝒜, LinearMap.range (Matrix.mulVecLin b))
        rw [Matrix.mulVec_mulVec, hcB a (h𝒜s ha), ← Matrix.mulVec_mulVec]
        have hm : a.mulVecLin (c *ᵥ v) ∈ LinearMap.range a.mulVecLin := LinearMap.mem_range_self _ _
        exact (le_iSup₂ (f := fun a (_ : a ∈ 𝒜) => LinearMap.range a.mulVecLin) a ha) hm
      intro v
      have hv : (ε + u) *ᵥ v ∈ ⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin := by
        rw [hrange]; exact ⟨v, rfl⟩
      have h2 := hle hv
      rw [Submodule.mem_comap, hrange] at h2
      exact h2
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    obtain ⟨z, hz⟩ := hR v
    have hz' : c *ᵥ ((ε + u) *ᵥ v) = (ε + u) *ᵥ z := hz.symm
    have hfix : (ε + u) *ᵥ (c *ᵥ ((ε + u) *ᵥ v)) = c *ᵥ ((ε + u) *ᵥ v) := by
      rw [hz', Matrix.mulVec_mulVec, hff]
    have hker : (ε + u) *ᵥ (c *ᵥ (v - (ε + u) *ᵥ v)) = 0 := by
      have h0 : ε *ᵥ (v - (ε + u) *ᵥ v) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hεf, sub_self]
      have h1 : ε *ᵥ (c *ᵥ (v - (ε + u) *ᵥ v)) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hc ε hε, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      calc (ε + u) *ᵥ (c *ᵥ (v - (ε + u) *ᵥ v)) = ((ε + u) * ε) *ᵥ (c *ᵥ (v - (ε + u) *ᵥ v)) := by
            rw [hfε]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hfix]
    have hsplit : v = (ε + u) *ᵥ v + (v - (ε + u) *ᵥ v) := by abel
    conv_rhs => rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add, hker, add_zero]
  have hfix := projection_eq_self_of_mem_bicommutant (E : Set (Matrix n n F)) π hπE hπ1 (ε + u) hcomm
  have hfS : ε + u ∈ Submodule.span F (E : Set (Matrix n n F)) := hfix ▸ hπs (ε + u)
  have : u = (ε + u) - ε := by abel
  rw [this]
  exact Submodule.sub_mem _ hfS hεS

end PadicSections.G.ZarhinThetaJacobians
