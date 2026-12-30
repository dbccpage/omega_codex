import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.FactorPreimage
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LatticePermutationAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

variable {B : Base} {D : Datum B}

lemma galoisMap_conj_factorPermutation {c : Coef B} {W0 : BasicWeightData D} (γ : AbsGaloisRat) (hγ : GalK D γ) {s : Ql B.p ≃ₐ[c.Ep] Ql B.p}
    {f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)} (hf : IsGalV c W0 s f) :
    IsGalV c W0 s (((PP W0 γ hγ).symm.toLinearMap.toAddMonoidHom).comp
      (f.comp (PP W0 γ hγ).toLinearMap.toAddMonoidHom)) := by
  refine ⟨fun r x => ?_, fun m m' H => ?_⟩
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, map_smul, hf.1]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe]
    refine (LinearEquiv.symm_apply_eq (PP W0 γ hγ)).2 ?_
    have e1 := PP_tprod_eq_tprod_perm W0 γ hγ (fun i => PiTensorProduct.tprod (Ql B.p) (m i))
    have e2 := PP_tprod_eq_tprod_perm W0 γ hγ (fun i => PiTensorProduct.tprod (Ql B.p) (m' i))
    refine (congrArg f e1).trans (Eq.trans ?_ e2.symm)
    refine hf.2 (fun i => m (pe γ hγ i)) (fun i => m' (pe γ hγ i)) ?_
    intro w σ σ' hs
    obtain ⟨σ'', h''⟩ := exists_factor_preimage_of_galoisMap hf (pe γ hγ ⟨w, σ⟩)
    have hj : (⟨(pe γ hγ ⟨w, σ⟩).1, σ''⟩ : Fac D) = pe γ hγ ⟨w, σ'⟩ := by
      apply ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.res_injective
      apply RingHom.ext
      intro x
      apply s.injective
      have a1 := RingHom.congr_fun (factorPerm_res_eq_comp γ hγ ⟨w, σ⟩) x
      have a2 := RingHom.congr_fun (factorPerm_res_eq_comp γ hγ ⟨w, σ'⟩) x
      have a3 := RingHom.congr_fun h'' (algebraMap D.K _ x)
      have a4 := RingHom.congr_fun hs (algebraMap D.K _ (gRes D γ hγ x))
      simp only [Fac.res, RingHom.comp_apply] at a1 a2 a3 a4 ⊢
      rw [a2]
      exact (a3.trans a1).trans a4.symm
    have h3 := H (pe γ hγ ⟨w, σ⟩).1 (pe γ hγ ⟨w, σ⟩).2 σ'' h''
    rw [hj] at h3
    exact h3

lemma PP_mem_Vlam (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ WeylModuleLattice (Zbp B) (WFb W0)) :
    PP W0 γ hγ x ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact Submodule.subset_span ⟨fun i => g (pe γ hγ i), fun i => hg (pe γ hγ i), PP_tprod_eq_tprod_perm W0 γ hγ g⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [show PP W0 γ hγ (a • x) = a • PP W0 γ hγ x from (PP W0 γ hγ).toLinearMap.map_smul_of_tower a x]
    exact Submodule.smul_mem _ a hx

lemma PP_mem_descendedBasicLattice (c : Coef B) (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) :
    ∀ x ∈ DescendedBasicLattice c W0, PP W0 γ hγ x ∈ DescendedBasicLattice c W0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ⟨PP_mem_Vlam W0 γ hγ hx.1, fun s f hf => ?_⟩
    have h := hx.2 s _ (galoisMap_conj_factorPermutation γ hγ hf)
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe] at h
    exact (LinearEquiv.symm_apply_eq _).1 h
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [show PP W0 γ hγ (a • x) = a • PP W0 γ hγ x from (PP W0 γ hγ).toLinearMap.map_smul_of_tower a x]
    exact Submodule.smul_mem _ a hx

end ArtinGaloisProofs.LatticePermutationAction
