import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Coordinates
import Mathlib.LinearAlgebra.FreeModule.PID

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cl_lat {R : ℕ} (A : Submodule ℤ_[p] (Fin R → ℤ_[p]))
    (hA : ∀ (c : ℤ_[p]) (a : Fin R → ℤ_[p]), c ≠ 0 → c • a ∈ A → a ∈ A) :
    ∃ (h : ℕ) (κ : (Fin R → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])), Function.Surjective κ ∧
      ∀ a, κ a = 0 ↔ a ∈ A := by
  have : Module.IsTorsionFree ℤ_[p] ((Fin R → ℤ_[p]) ⧸ A) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun c x hcx => ?_
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      by_cases hc : c = 0
      · exact Or.inl hc
      · right
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcx
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hA c a hc hcx)
  let bs := Module.finBasis ℤ_[p] ((Fin R → ℤ_[p]) ⧸ A)
  refine ⟨_, bs.equivFun.toLinearMap ∘ₗ A.mkQ, ?_, fun a => ?_⟩
  · rw [LinearMap.coe_comp]
    exact bs.equivFun.surjective.comp (Submodule.mkQ_surjective A)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
