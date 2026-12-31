import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.IntegralClosureAction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.FrobeniusPolynomial

noncomputable section
open scoped Classical Pointwise

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.H PadicSections.B

section

variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] [FiniteDimensional L M] [IsGalois L M]
  (V : HPlace k L) [Algebra V.1 M] [IsScalarTower V.1 L M] [IsDiscreteValuationRing V.1]

set_option linter.unusedSectionVars false

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ galoisActionIntegralClosure

theorem decomposition_fixes_const_of_pow_eq_self {ka' : Type} [Field ka'] (ι : ka' →+* M) (hB : ∀ a, IsIntegral V.1 (ι a))
    (hrange : ∀ (σ : M ≃ₐ[L] M) a, ∃ c, ι c = σ (ι a))
    (P : Ideal (integralClosure V.1 M)) (hPm : P.IsMaximal)
    (hlo : P.comap (algebraMap V.1 (integralClosure V.1 M)) = IsLocalRing.maximalIdeal V.1)
    [Finite (V.1 ⧸ IsLocalRing.maximalIdeal V.1)] (Q k' : ℕ)
    (hN : Nat.card (V.1 ⧸ IsLocalRing.maximalIdeal V.1) = Q ^ k') (h2 : 2 ≤ Q ^ k')
    (σ : M ≃ₐ[L] M) (hσ : σ • P = P) (a : ka') (ha : a ^ Q = a) : σ (ι a) = ι a := by
  set p := IsLocalRing.maximalIdeal V.1
  haveI := hPm
  letI : Field (integralClosure V.1 M ⧸ P) := Ideal.Quotient.field P
  letI : Field (V.1 ⧸ p) := Ideal.Quotient.field p
  let ψ : V.1 ⧸ p →+* integralClosure V.1 M ⧸ P := Ideal.quotientMap P (algebraMap V.1 (integralClosure V.1 M)) (by rw [hlo])
  have hψ : Function.Injective ψ := Ideal.quotientMap_injective' (by rw [hlo])
  let ea : integralClosure V.1 M := ⟨ι a, hB a⟩
  have hz : (Ideal.Quotient.mk P ea) ^ (Q ^ k') = Ideal.Quotient.mk P ea := by
    apply pow_pow_eq_self_of_pow_eq_self₂
    rw [← map_pow]
    congr 1
    exact Subtype.ext (by simp [ea, ← map_pow, ha])
  haveI := Fintype.ofFinite (V.1 ⧸ p)
  have hr : ∀ w, ψ w ^ (Q ^ k') = ψ w := by
    intro w
    rw [← map_pow, ← hN, Nat.card_eq_fintype_card, FiniteField.pow_card]
  obtain ⟨w, hw⟩ := exists_eq_of_pow_eq_self_of_card_eq ψ hψ (Q ^ k') h2 hN hr _ hz
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hdiff : ea - algebraMap V.1 (integralClosure V.1 M) b ∈ P := by
    rw [← Ideal.Quotient.eq]
    rw [← hw]
    rfl
  have hσd : σ • (ea - algebraMap V.1 (integralClosure V.1 M) b) ∈ P := by
    have := Ideal.smul_mem_pointwise_smul σ _ P hdiff
    rwa [hσ] at this
  obtain ⟨c, hc⟩ := hrange σ a
  have hfixb : ((σ • algebraMap V.1 (integralClosure V.1 M) b : integralClosure V.1 M) : M) = ((algebraMap V.1 (integralClosure V.1 M) b : integralClosure V.1 M) : M) := by
    rw [coe_smul_integralClosure]
    have : ((algebraMap V.1 (integralClosure V.1 M) b : integralClosure V.1 M) : M) = algebraMap L M (b : L) := by
      change algebraMap V.1 M b = _
      rw [IsScalarTower.algebraMap_apply V.1 L M]
      rfl
    rw [this]; exact σ.commutes _
  by_contra hne
  have hca : c - a ≠ 0 := by
    intro h0; apply hne; rw [← hc, sub_eq_zero.1 h0]
  let u : integralClosure V.1 M := ⟨ι (c - a), hB (c - a)⟩
  have hu : u = σ • (ea - algebraMap V.1 (integralClosure V.1 M) b) - (ea - algebraMap V.1 (integralClosure V.1 M) b) := by
    apply Subtype.ext
    have e1 : ((σ • (ea - algebraMap V.1 (integralClosure V.1 M) b) : integralClosure V.1 M) : M) = σ (ι a) - ((algebraMap V.1 (integralClosure V.1 M) b : integralClosure V.1 M) : M) := by
      rw [smul_sub, Subalgebra.coe_sub, hfixb, coe_smul_integralClosure]
    rw [Subalgebra.coe_sub, e1]
    simp [u, ea, map_sub, hc]
  have huP : u ∈ P := by rw [hu]; exact P.sub_mem hσd hdiff
  have hunit : IsUnit u := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ι (c - a)⁻¹, hB _⟩, Subtype.ext ?_⟩
    show ι (c - a) * ι (c - a)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hca, map_one]
  exact hPm.ne_top (Ideal.eq_top_of_isUnit_mem P huP hunit)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
