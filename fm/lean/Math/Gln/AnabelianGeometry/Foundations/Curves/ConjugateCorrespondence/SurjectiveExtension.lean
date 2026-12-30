import Mathlib
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.CorrespondenceSurjectiveExtension

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem ext_core [FiniteDimensional K L] (α : L) (hα : K⟮α⟯ = ⊤) (sK : K →+* K)
    (hfix : ∀ n, sK ((minpoly K α).coeff n) = (minpoly K α).coeff n) :
    ∃ ψ : L →+* L, (∀ c, ψ (algebraMap K L c) = algebraMap K L (sK c)) ∧ ψ α = α := by
  have hint : IsIntegral K α := .of_finite K α
  let e : AdjoinRoot (minpoly K α) ≃ₐ[K] L :=
    (adjoinRootEquivAdjoin K hint).trans ((equivOfEq hα).trans topEquiv)
  have hmap : (minpoly K α).map sK = minpoly K α := by
    ext n; rw [coeff_map, hfix]
  have h0 : eval₂ ((algebraMap K L).comp sK) α (minpoly K α) = 0 := by
    rw [← eval₂_map, hmap, ← aeval_def, minpoly.aeval]
  let lf := AdjoinRoot.lift ((algebraMap K L).comp sK) α h0
  have he : e (AdjoinRoot.root (minpoly K α)) = α := by
    simp [e, adjoinRootEquivAdjoin_apply_root]
  refine ⟨lf.comp e.symm.toRingEquiv.toRingHom, fun c => ?_, ?_⟩
  · show lf (e.symm (algebraMap K L c)) = _
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]; rfl
  · show lf (e.symm α) = α
    have : e.symm α = AdjoinRoot.root (minpoly K α) := by rw [AlgEquiv.symm_apply_eq, he]
    rw [this, AdjoinRoot.lift_root]

theorem surj_of (α : L) (hα : K⟮α⟯ = ⊤) (ψ : L →+* L) (hK : ∀ c, ∃ c', ψ (algebraMap K L c') = algebraMap K L c)
    (hα' : ψ α = α) : Function.Surjective ψ := by
  let E : IntermediateField K L := { ψ.fieldRange with
    algebraMap_mem' := fun c => by obtain ⟨c', h⟩ := hK c; exact ⟨_, h⟩ }
  have hle : K⟮α⟯ ≤ E := adjoin_simple_le_iff.2 ⟨α, hα'⟩
  intro y
  have : y ∈ E := hle (hα ▸ mem_top)
  obtain ⟨x, hx⟩ := this
  exact ⟨x, hx⟩

end PadicSections.G.CorrespondenceSurjectiveExtension
