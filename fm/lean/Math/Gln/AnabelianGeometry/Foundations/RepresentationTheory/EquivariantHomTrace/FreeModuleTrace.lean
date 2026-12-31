import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EquivariantHomTrace.Statement

namespace PadicSections
namespace G
namespace ConjugationTraceFormulaProof
open PadicSections.G.ConjugationTraceFormula

variable {A : Type} [CommRing A] {G : Type} [Group G] {P : Type} [AddCommGroup P] [Module A P]

theorem repr_rho {Γ : Subgroup G} (ρP : Representation A G P) {ι : Type}
    (b : Module.Basis (Γ × ι) A P) (hb : ∀ (γ δ : Γ) (i : ι), ρP γ (b (δ, i)) = b (γ * δ, i))
    (τ : Γ) (x : P) (ε : Γ) (j : ι) :
    b.repr (ρP τ x) (ε, j) = b.repr x (τ⁻¹ * ε, j) := by
  classical
  have h : (Finsupp.lapply (ε, j) ∘ₗ b.repr.toLinearMap ∘ₗ ρP (τ : G)) =
      (Finsupp.lapply (τ⁻¹ * ε, j) ∘ₗ b.repr.toLinearMap) := by
    refine b.ext (fun y => ?_)
    obtain ⟨δ, i⟩ := y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, hb,
      Module.Basis.repr_self]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    simp only [Prod.mk.injEq, eq_inv_mul_iff_mul_eq]
  exact congrArg (fun f => f x) h

def conjInvElement {Γ : Subgroup G} (hΓ : Γ.Normal) (σ : G) (δ : Γ) : Γ :=
  ⟨σ⁻¹ * (δ : G)⁻¹ * σ, by simpa using hΓ.conj_mem _ (inv_mem δ.2) σ⁻¹⟩

theorem trace_formula {Γ : Subgroup G} [Fintype Γ] (hΓ : Γ.Normal) (ρP : Representation A G P)
    {ι : Type} [Fintype ι] (b : Module.Basis (Γ × ι) A P)
    (hb : ∀ (γ δ : Γ) (i : ι), ρP γ (b (δ, i)) = b (γ * δ, i)) (σ : G) (γ : Γ) :
    LinearMap.trace A P (ρP (σ * γ)⁻¹) = ∑ δ : Γ, ∑ i : ι,
      b.repr (ρP σ⁻¹ (b (1, i))) (conjInvElement hΓ σ δ * γ * δ, i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace A b, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun δ _ => Finset.sum_congr rfl (fun i _ => ?_))
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  have hbδ : b (δ, i) = ρP δ (b (1, i)) := by rw [hb]; simp
  have hg : ((σ * γ)⁻¹ * δ : G) = ((γ⁻¹ * (conjInvElement hΓ σ δ)⁻¹ : Γ) : G) * σ⁻¹ := by
    simp only [conjInvElement, Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [hbδ, ← Module.End.mul_apply, ← map_mul, hg, map_mul, Module.End.mul_apply,
    repr_rho ρP b hb]
  congr 2
  group

end ConjugationTraceFormulaProof
end G
end PadicSections
