import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.NormProperty

namespace PadicSections
namespace G
namespace MarkedGroupNormTransport

open MarkedGroupNormProperty

variable {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']

theorem markedGroupNormProperty_of_equiv {l r : ℕ} (e : G ≃ₜ* G') (c : Fin r → G) (c' : Fin r → G')
    (hc : ∀ i, c' i = e (c i)) (h : markedGroupNormProperty₂ l G' c') : markedGroupNormProperty₂ l G c := by
  intro H hH
  let em : G ≃* G' := e.toMulEquiv
  let H₁ : Subgroup G' := H.map em.toMonoidHom
  have hH1 : ∀ x, e x ∈ H₁ ↔ x ∈ H := fun x => by
    rw [Subgroup.mem_map_equiv]; simp [em]
  have hoH₁ : IsOpen (H₁ : Set G') := by
    have : (H₁ : Set G') = e '' (H : Set G) := by
      rw [Subgroup.coe_map]; rfl
    rw [this]; exact e.toHomeomorph.isOpenMap _ hH
  obtain ⟨H₁', hle₁, ho₁, hfi₁, P⟩ := h H₁ hoH₁
  let H' : Subgroup G := H₁'.map em.symm.toMonoidHom
  have hH' : ∀ x, x ∈ H' ↔ e x ∈ H₁' := fun x => by
    rw [Subgroup.mem_map_equiv]; exact Iff.rfl
  have hle : H' ≤ H := fun x hx => (hH1 x).1 (hle₁ ((hH' x).1 hx))
  have ho' : IsOpen (H' : Set G) := by
    have : (H' : Set G) = e.symm '' (H₁' : Set G') := by
      rw [Subgroup.coe_map]; rfl
    rw [this]; exact e.symm.toHomeomorph.isOpenMap _ ho₁
  let eH : H ≃* H₁ := em.subgroupMap H
  have heH : ∀ x : H, ((eH x : H₁) : G') = e x := fun x => rfl
  let K : Subgroup H := H'.subgroupOf H
  let K' : Subgroup H₁ := H₁'.subgroupOf H₁
  have hK : ∀ x : H, eH x ∈ K' ↔ x ∈ K := fun x => by
    simp only [K, K', Subgroup.mem_subgroupOf, heH, hH']
  have hK' : ∀ x : H₁, eH.symm x ∈ K ↔ x ∈ K' := fun x => by
    rw [← hK, MulEquiv.apply_symm_apply]
  have : K'.FiniteIndex := hfi₁
  have hfi : K.FiniteIndex := TransferUnderIsomorphism.finiteIndex_of eH.symm K' K hK'
  refine ⟨H', hle, ho', hfi, fun ch hker hur => ?_⟩
  let f1 : H₁' ≃* H' := em.symm.subgroupMap H₁'
  have hf1 : ∀ y : H₁', ((f1 y : H') : G) = e.symm y := fun y => rfl
  let ch₁ : H₁' →* Multiplicative (ZMod l) := ch.comp f1.toMonoidHom
  have hch : ∀ y : H', ch₁ ⟨e y, (hH' y).1 y.2⟩ = ch y := fun y => by
    show ch (f1 ⟨e y, _⟩) = ch y
    congr 1; apply Subtype.ext; rw [hf1]; simp
  have hker₁ : IsOpen (ch₁.ker : Set H₁') := by
    have hcont : Continuous (fun y : H₁' => (f1 y : H')) :=
      Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
    have : (ch₁.ker : Set H₁') = (fun y : H₁' => (f1 y : H')) ⁻¹' (ch.ker : Set H') := by
      ext y; simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker]; rfl
    rw [this]; exact hker.preimage hcont
  have hur₁ : ∀ (i : Fin r) (w : G'), sdEval H₁' ch₁ (placeElement₂ H₁' (c' i) w) = 0 := by
    intro i w
    have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
    have hp : placeElement₂ H₁' (e (c i)) (e (e.symm w)) = e (placeElement₂ H' (c i) (e.symm w)) :=
      placeElement_mulEquiv em H' H₁' (fun x => (hH' x).symm) (c i) (e.symm w)
    have hv : ∀ y, sdEval H₁' ch₁ (e y) = sdEval H' ch y :=
      eval_map em H' H₁' (fun x => (hH' x).symm) ch ch₁ hch
    rw [hc i, hw, hp, hv]
    exact hur i (e.symm w)
  have hP := P ch₁ hker₁ hur₁
  ext g
  have ht := TransferUnderIsomorphism.transfer_eq eH K K' hK
    (ch.comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom)
    (ch₁.comp (Subgroup.subgroupOfEquivOfLe hle₁).toMonoidHom) (fun x => ?_) g
  · rw [MonoidHom.one_apply, ← ht, hP, MonoidHom.one_apply]
  · show ch (f1 _) = ch _
    congr 1; apply Subtype.ext; rw [hf1]
    show e.symm ((eH (x : H) : H₁) : G') = ((x : H) : G)
    rw [heH]; simp

end MarkedGroupNormTransport
end G
end PadicSections
