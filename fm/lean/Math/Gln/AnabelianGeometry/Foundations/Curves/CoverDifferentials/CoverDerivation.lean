import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FunctionFieldOverConstants

theorem functionsOver_baseField_eq_baseFunctions {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) (hC : C.IsCurveModel) :
    C.FunctionSubfieldOver (k0 k k Ω) = C.F₀ := by
  apply le_antisymm
  · apply Subfield.closure_le.2
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact hx
    · obtain ⟨c, rfl⟩ := (AlgHom.mem_fieldRange).1 ha
      have := hC.2.2.2.1 c
      rwa [IsScalarTower.algebraMap_apply k Ω C.F] at this
  · exact fun x hx => Subfield.subset_closure (Or.inl hx)

end FunctionFieldOverConstants

theorem coverDifferentialsFirstProperty_of_derivation (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hMp0 : FunctionFieldMapProperties) : CoverDifferentialsFirstProperty := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ Δ G _ _ hG j ρ hcov
  have : IsAlgClosed Ω := hU.2.2.1
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  obtain ⟨Δ'⟩ := hDe p k k Ω hp hU C₁ hC₁
  have hD2 := (hDe2 p k k Ω hp hU C hC Δ).1
  have hD2' := (hDe2 p k k Ω hp hU C₁ hC₁ Δ').1
  have hinj : Function.Injective j := (j : C.F →+* C₁.F).injective
  have hc0 : Δ'.dr (j Δ.t₀) ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := (hD2' _).1 h0
    have hfix : ∀ g, ρ g y = y := by
      intro g
      have h1 : ρ g (j Δ.t₀) = j Δ.t₀ := (hcov.2.2.2.2 _).1 ⟨Δ.t₀, rfl⟩ g
      rw [hy, map_pow] at h1
      exact frobenius_inj C₁.F p (by simpa only [frobenius_def] using h1)
    obtain ⟨z, rfl⟩ := (hcov.2.2.2.2 y).2 hfix
    have ht : Δ.t₀ = z ^ p := hinj (by rw [map_pow]; exact hy)
    have h2 := (hD2 Δ.t₀).2 ⟨z, ht⟩
    rw [Δ.h₁] at h2
    exact one_ne_zero h2
  obtain ⟨Dc, hDc⟩ := (PadicSections.V.CBaseT_base Ω C₁.F hC₁.1).2.2.1 _ hc0
  have hF₀ : j Δ.t₀ ∈ C₁.F₀ := by
    have := (hMp0 p k k Ω hp hU C C₁ hC hC₁ j hcov.1).2.2.2.1 (k0 k k Ω) le_rfl Δ.t₀
      (by rw [FunctionFieldOverConstants.functionsOver_baseField_eq_baseFunctions C hC]; exact Δ.h₀)
    rwa [FunctionFieldOverConstants.functionsOver_baseField_eq_baseFunctions C₁ hC₁] at this
  refine ⟨CoordinateDerivation₂.mk (j Δ.t₀) ((Δ'.dr (j Δ.t₀))⁻¹ • Δ'.dr) (Δ'.K₀ + Dc) hF₀ ?_ ?_, rfl⟩
  · rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc0]
  · intro W τ hτ
    have hτ0 := PadicSections.B.Voc_unif_ne_zero W hτ
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, Δ'.hK W τ hτ, hDc W τ hτ,
      Finsupp.add_apply, neg_add, zpow_add₀ hτ0, zpow_neg, mul_comm, zpow_neg]

end PadicSections.G.Mv
