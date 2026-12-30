import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Defs
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EquivariantHomTrace.Statement

noncomputable section

namespace PadicSections
namespace G
namespace TwistedClassTraces

open PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula

theorem twistedClassTraces_twSim_iff {D : Type} [Group D] (α : D ≃* D) (U : Subgroup D) [U.Normal]
    (g g' : D) : TwSim α U g g' ↔
      ∃ h : D, (g' : D ⧸ U) = (h : D ⧸ U) * (g : D ⧸ U) * ((α h : D) : D ⧸ U)⁻¹ := by
  unfold TwSim
  refine exists_congr fun h => ?_
  rw [← QuotientGroup.eq]
  simp [mul_assoc]

theorem twistedClassTraces_symm {D : Type} [Group D] (α : D ≃* D) (U : Subgroup D) [U.Normal]
    {g g' : D} (h : TwSim α U g g') : TwSim α U g' g := by
  rw [twistedClassTraces_twSim_iff] at h ⊢
  obtain ⟨h, hh⟩ := h
  refine ⟨h⁻¹, ?_⟩
  rw [hh, map_inv]
  simp only [QuotientGroup.mk_inv, inv_inv]
  group

theorem twistedClassTraces_trans {D : Type} [Group D] (α : D ≃* D) (U : Subgroup D) [U.Normal]
    {g g' g'' : D} (h : TwSim α U g g') (h' : TwSim α U g' g'') : TwSim α U g g'' := by
  rw [twistedClassTraces_twSim_iff] at h h' ⊢
  obtain ⟨h, hh⟩ := h
  obtain ⟨h', hh'⟩ := h'
  refine ⟨h' * h, ?_⟩
  rw [hh', hh, map_mul]
  simp only [QuotientGroup.mk_mul, mul_inv_rev]
  group

theorem twistedClassTraces_trace {D k M : Type} [Group D] [CommRing k] [AddCommGroup M] [Module k M]
    [Module.Free k M] [Module.Finite k M] (π : Representation k D M) (α : D ≃* D)
    (U : Subgroup D) (Φ : M →ₗ[k] M) (hU : ∀ u ∈ U, π u = 1)
    (hΦ : ∀ g, Φ * π g = π (α g) * Φ) {g g' : D} (hs : TwSim α U g g') :
    LinearMap.trace k M (π g' * Φ) = LinearMap.trace k M (π g * Φ) := by
  obtain ⟨h, hu⟩ := hs
  have e1 : π g' = π h * π g * π (α h)⁻¹ := by
    have : g' * (g'⁻¹ * (h * g * (α h)⁻¹)) = h * g * (α h)⁻¹ := by group
    rw [← map_mul, ← map_mul, ← this, map_mul, hU _ hu, mul_one]
  have e2 : π (α h)⁻¹ * Φ = Φ * π h⁻¹ := by rw [← map_inv α h, ← hΦ]
  have e3 : π h⁻¹ * π h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rw [e1, mul_assoc, e2, ← mul_assoc, mul_assoc (π h), LinearMap.trace_mul_comm, ← mul_assoc, e3,
    one_mul]

theorem twistedClassTraces_reps {G : Type} [Group G] (Γ : Subgroup G) [Fintype Γ] (σ : G) :
    ∃ S' : Finset Γ, Reps Γ σ S' := by
  classical
  let s : Setoid Γ :=
    { r := fun γ γ' => ∃ δ : Γ, (δ : G) * (σ * γ) * (δ : G)⁻¹ = σ * γ'
      iseqv := ⟨fun γ => ⟨1, by simp⟩, fun {γ γ'} ⟨δ, hδ⟩ => ⟨δ⁻¹, by
          rw [← hδ]; simp only [Subgroup.coe_inv, inv_inv]; group⟩,
        fun {γ γ' γ''} ⟨δ, hδ⟩ ⟨δ', hδ'⟩ => ⟨δ' * δ, by
          rw [← hδ', ← hδ]; simp only [Subgroup.coe_mul, mul_inv_rev]; group⟩⟩ }
  refine ⟨Finset.univ.image (fun γ => (Quotient.mk s γ).out), fun γ => ?_⟩
  refine ⟨(Quotient.mk s γ).out, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
  · exact Quotient.exact (Quotient.out_eq (Quotient.mk s γ)).symm
  · rintro t ⟨ht, hγt⟩
    obtain ⟨γ', -, rfl⟩ := Finset.mem_image.mp ht
    have h1 : Quotient.mk s γ = Quotient.mk s (Quotient.mk s γ').out := Quotient.sound hγt
    rw [Quotient.out_eq] at h1
    rw [h1]

end TwistedClassTraces
end G
end PadicSections
