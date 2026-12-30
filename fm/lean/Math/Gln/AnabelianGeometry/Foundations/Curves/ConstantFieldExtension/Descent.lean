import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.OrdinaryFrobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace GoodRepConstantExtension

open OrdinaryFrobeniusCriterion

theorem restrictedRep_apply {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)} {E : Type} [Field E]
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (Φ : HE.GK M ≃* M.fixingSubgroup)
    (g : HE.GK M) : wT W Φ g = W ((Φ g : M.fixingSubgroup) : HE.GK K) := rfl

theorem good {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)} (l : ℕ) [Fact l.Prime]
    {E : Type} [Field E] [Algebra ℚ_[l] E] [TopologicalSpace E]
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E)
    (φ : HE.Cl M ≃+* HE.Cl K) (Φ : HE.GK M ≃* M.fixingSubgroup) (hΦ : Continuous Φ)
    (hcomp : ∀ (σ : HE.GK M) (x : HE.Cl M), φ (σ x) = (Φ σ : HE.GK K) (φ x))
    (hW : FunctionFieldLFunctionRoots.IsUnramifiedOneModCube l W) : FunctionFieldLFunctionRoots.IsUnramifiedOneModCube l (wT W Φ) := by
  obtain ⟨⟨hc, hU⟩, hL⟩ := hW
  refine ⟨⟨fun i k => ?_, fun w hw σ hσ => ?_⟩, fun g i k => ?_⟩
  · exact (hc i k).comp (continuous_subtype_val.comp hΦ)
  · rw [restrictedRep_apply]
    exact hU _ (comap_symm_ne_top φ w hw) _ (inertAt_comap_symm_of_compatible φ σ _ (hcomp σ) w hσ)
  · rw [restrictedRep_apply]
    exact hL _ i k

theorem deg {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)} (p : ℕ)
    {E : Type} [Field E] (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E)
    (φ : HE.Cl M ≃+* HE.Cl K) (Φ : HE.GK M ≃* M.fixingSubgroup)
    (hcomp : ∀ (σ : HE.GK M) (x : HE.Cl M), φ (σ x) = (Φ σ : HE.GK K) (φ x))
    (hfix : ∀ g : HE.GK K, (∀ c ∈ HE.kSet (K := K) p, g c = c) → ∀ x ∈ M, g x = x)
    (hD : FunctionFieldLFunctionRoots.TauEqFourOnGeometricPart p (wT W Φ)) : FunctionFieldLFunctionRoots.TauEqFourOnGeometricPart p W := by
  intro g hg
  have hgM : g ∈ M.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 (hfix g hg.2)
  set σ' := Φ.symm ⟨g, hgM⟩ with hσ'
  have hΦσ : Φ σ' = ⟨g, hgM⟩ := by rw [hσ', MulEquiv.apply_symm_apply]
  have hbar : σ' ∈ HE.barPart (K := M) p ⊤ := by
    refine ⟨Subgroup.mem_top _, fun c hc => ?_⟩
    obtain ⟨n, hn, hcn⟩ := hc
    have hφc : φ c ∈ HE.kSet (K := K) p := ⟨n, hn, by rw [← map_pow, hcn]⟩
    apply φ.injective
    rw [hcomp, hΦσ]
    exact hg.2 _ hφc
  have h4 := hD σ' hbar
  unfold HE.tau at h4 ⊢
  rw [restrictedRep_apply, hΦσ] at h4
  exact h4

end GoodRepConstantExtension
end G
end PadicSections
