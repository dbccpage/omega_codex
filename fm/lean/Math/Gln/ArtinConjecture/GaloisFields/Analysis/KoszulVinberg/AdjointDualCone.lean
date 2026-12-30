import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.DualConeAdjoint
open ArtinGalois.TFanR MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_adjoint (f : E →ₗ[ℝ] E) : LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
  simp

theorem mem_closure_map {Ω : Set E} (A : E →L[ℝ] E) (hA : ∀ x ∈ Ω, A x ∈ Ω) {x : E}
    (hx : x ∈ closure Ω) : A x ∈ closure Ω :=
  map_mem_closure A.continuous hx hA

theorem adj_mem_openDualCone_iff {Ω : Set E} (A : E ≃L[ℝ] E) (h1 : ∀ x ∈ Ω, A x ∈ Ω)
    (h2 : ∀ x ∈ Ω, A.symm x ∈ Ω) (ξ : E) :
    ContinuousLinearMap.adjoint (A : E →L[ℝ] E) ξ ∈ openDualCone Ω ↔ ξ ∈ openDualCone Ω := by
  constructor
  · intro h y hy hy0
    have hx := mem_closure_map (A.symm : E →L[ℝ] E) h2 hy
    have hx0 : A.symm y ≠ 0 := by simpa using hy0
    have := h (A.symm y) hx hx0
    rw [ContinuousLinearMap.adjoint_inner_left] at this
    simpa using this
  · intro h x hx hx0
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact h (A x) (mem_closure_map (A : E →L[ℝ] E) h1 hx) (by simpa using hx0)

end ArtinGaloisProofs.DualConeAdjoint
