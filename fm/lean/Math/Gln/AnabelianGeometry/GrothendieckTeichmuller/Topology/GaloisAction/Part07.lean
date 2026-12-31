import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part06

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem isCoveringMap_pullback_fst (p : C(Y, X)) (h : C(Z, X)) (hp : IsCoveringMap p) :
    IsCoveringMap (fun w : {w : Z × Y // h w.1 = p w.2} => w.1.1) := by
  intro z
  obtain ⟨iI, U, hxU, hU, hpU, H, hH⟩ := hp (h z)
  have hc : Continuous (fun w : {w : Z × Y // h w.1 = p w.2} => w.1.1) := by fun_prop
  let K : (fun w : {w : Z × Y // h w.1 = p w.2} => w.1.1) ⁻¹' (h ⁻¹' U) ≃ₜ
      ↥(h ⁻¹' U) × (p ⁻¹' {h z}) :=
  { toFun := fun w => (⟨w.1.1.1, w.2⟩,
        (H ⟨w.1.1.2, by show p _ ∈ U; rw [← w.1.2]; exact w.2⟩).2)
    invFun := fun c => ⟨⟨(c.1.1, (H.symm (⟨h c.1.1, c.1.2⟩, c.2)).1),
        by rw [apply_trivialization_symm _ H hH]⟩, c.1.2⟩
    left_inv := by
      rintro ⟨⟨⟨z', y⟩, hzy⟩, hw⟩
      apply Subtype.ext; apply Subtype.ext
      refine Prod.ext rfl ?_
      exact congrArg Subtype.val (trivialization_symm_mk_snd _ H hH ⟨y, _⟩ _ hzy)
    right_inv := by
      rintro ⟨v, i⟩
      refine Prod.ext rfl ?_
      exact trivialization_snd_symm _ H _ _
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := p ⁻¹' {h z}) ⟨inferInstance, h ⁻¹' U, hxU, hU.preimage h.continuous,
      (hU.preimage h.continuous).preimage hc, K, fun _ => rfl⟩

theorem finite_fibre_pullback_fst (p : C(Y, X)) (h : C(Z, X)) (hf : ∀ x, (p ⁻¹' {x}).Finite) (z : Z) :
    ((fun w : {w : Z × Y // h w.1 = p w.2} => w.1.1) ⁻¹' {z}).Finite := by
  refine (((Set.finite_singleton z).prod (hf (h z))).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨z', y⟩, hzy⟩ hw
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
  subst hw
  exact ⟨rfl, hzy.symm⟩

theorem finite_fibre_fibreProduct_to_base (p : C(Y, X)) (h : C(Z, X)) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hg : ∀ x, (h ⁻¹' {x}).Finite) (x : X) :
    ((fun w : {w : Z × Y // h w.1 = p w.2} => h w.1.1) ⁻¹' {x}).Finite := by
  refine (((hg x).prod (hf x)).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨z', y⟩, hzy⟩ hw
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
  refine ⟨hw, ?_⟩
  show p y = x
  rw [← hzy]; exact hw

end

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
