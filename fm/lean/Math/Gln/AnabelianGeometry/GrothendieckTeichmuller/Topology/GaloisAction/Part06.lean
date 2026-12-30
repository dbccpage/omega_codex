import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part05

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem isCoveringMap_fibreProduct_to_base (p : C(Y, X)) (h : C(Z, X)) (hp : IsCoveringMap p) (hh : IsCoveringMap h) :
    IsCoveringMap (fun w : {w : Z × Y // h w.1 = p w.2} => h w.1.1) := by
  intro x
  obtain ⟨iI, U, hxU, hU, hpU, H, hH⟩ := hp x
  obtain ⟨iF, U', hxU', hU', hhU', H', hH'⟩ := hh x
  have hc : Continuous (fun w : {w : Z × Y // h w.1 = p w.2} => h w.1.1) := by fun_prop
  let K : (fun w : {w : Z × Y // h w.1 = p w.2} => h w.1.1) ⁻¹' (U ∩ U') ≃ₜ
      ↥(U ∩ U') × ((h ⁻¹' {x}) × (p ⁻¹' {x})) :=
  { toFun := fun w => (⟨h w.1.1.1, w.2⟩, ((H' ⟨w.1.1.1, w.2.2⟩).2,
        (H ⟨w.1.1.2, by show p _ ∈ U; rw [← w.1.2]; exact w.2.1⟩).2))
    invFun := fun c => ⟨⟨((H'.symm (⟨c.1.1, c.1.2.2⟩, c.2.1)).1, (H.symm (⟨c.1.1, c.1.2.1⟩, c.2.2)).1),
        by rw [apply_trivialization_symm _ H' hH', apply_trivialization_symm _ H hH]⟩,
        by show h _ ∈ U ∩ U'; rw [apply_trivialization_symm _ H' hH']; exact c.1.2⟩
    left_inv := by
      rintro ⟨⟨⟨z, y⟩, hzy⟩, hw⟩
      apply Subtype.ext; apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact congrArg Subtype.val (trivialization_symm_mk_snd _ H' hH' ⟨z, hw.2⟩ _ rfl)
      · exact congrArg Subtype.val (trivialization_symm_mk_snd _ H hH ⟨y, _⟩ _ hzy)
    right_inv := by
      rintro ⟨v, i, j⟩
      refine Prod.ext (Subtype.ext (apply_trivialization_symm _ H' hH' _)) (Prod.ext ?_ ?_)
      · exact trivialization_snd_symm _ H' _ _
      · exact trivialization_snd_symm _ H _ _
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := (h ⁻¹' {x}) × (p ⁻¹' {x})) ⟨inferInstance, U ∩ U', ⟨hxU, hxU'⟩, hU.inter hU',
      (hU.inter hU').preimage hc, K, fun _ => rfl⟩

end

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
