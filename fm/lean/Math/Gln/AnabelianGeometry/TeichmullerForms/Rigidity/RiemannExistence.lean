import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.GenusComparison
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Markings
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Unramified
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open scoped Pointwise

theorem normal_iSup_stabilizer (k F Ω : Type*) [Field k] [Field F] [Field Ω] [Algebra k F]
    [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] :
    (⨆ w : Place k Ω, MulAction.stabilizer (Ω ≃ₐ[F] Ω) w.ring).Normal := by
  set I := ⨆ w : Place k Ω, MulAction.stabilizer (Ω ≃ₐ[F] Ω) w.ring
  suffices ∀ σ, I ≤ I.comap (MulAut.conj σ).toMonoidHom from ⟨fun _ h σ => this σ h⟩
  refine fun σ => iSup_le fun w δ hδ => ?_
  obtain ⟨w', h⟩ := w.exists_over (σ.toAlgHom.restrictScalars k)
  have : σ • w.ring = w'.ring := smul_valuationSubring_eq_iff.2 fun x => (h x).symm
  exact Subgroup.mem_comap.2 (Subgroup.mem_iSup_of_mem w' (by simpa [← this, mul_smul] using hδ))

theorem riemannExistence : RiemannExistence := by
  refine ⟨fun k F Ω _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  have := Algebra.charZero_of_charZero k F
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  have := normal_iSup_stabilizer k F Ω
  let I := ⨆ w : Place k Ω, MulAction.stabilizer (Ω ≃ₐ[F] Ω) w.ring
  have := I.is_normal_topologicalClosure
  let E := IntermediateField.fixedField I.topologicalClosure
  let ρ : (Ω ≃ₐ[F] Ω) →ₜ* (E ≃ₐ[F] E) := ⟨_, InfiniteGalois.restrictNormalHom_continuous E⟩
  have hρ : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective Ω
  have hker : ρ.toMonoidHom.ker = I.topologicalClosure := E.restrictNormalHom_ker.trans
    (InfiniteGalois.fixingSubgroup_fixedField ⟨_, I.isClosed_topologicalClosure⟩)
  obtain ⟨a, b, c, h, -⟩ := AnabelianReciprocityLaw.Layers.Riemann.exists_presentation inferInstance (libraryGenus k F)
    (p := ![]) (Function.injective_of_subsingleton _) ρ.toMonoidHom (map_continuous ρ) hρ fun N hN => by
    rw [hker]
    refine ⟨fun h V O δ _ ⟨hO, hδ⟩ => h (I.le_topologicalClosure ?_),
      fun h => I.topologicalClosure_minimal (iSup_le fun w δ hδ => ?_) hN⟩
    · refine Subgroup.mem_iSup_of_mem ⟨O, fun e => V.2.2 (by rw [← hO, e]; rfl), fun c => ?_⟩
        (smul_valuationSubring_eq_iff.2 hδ)
      exact IsScalarTower.algebraMap_apply k F Ω c ▸ hO.ge (V.2.1 c)
    · exact h (w.under F).toLibrary w.ring δ (by simp) ⟨rfl, smul_valuationSubring_eq_iff.1 hδ⟩
  exact ⟨.of (E ≃ₐ[F] E), ρ, a, b, hρ, Subsingleton.elim c ![] ▸ h, hker⟩

end MainClauses.AnabelianReciprocity.Forms.Rigidity
