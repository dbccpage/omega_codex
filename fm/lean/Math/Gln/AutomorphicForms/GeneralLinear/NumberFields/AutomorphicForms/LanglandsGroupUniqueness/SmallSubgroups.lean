import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Filter Topology Matrix Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

namespace GeneralLinearForms.Unique

theorem s_small : St_small := fun G Γ _ γ s => by
  refine ⟨fun d π => ?_, fun H e ρ o => ?_⟩
  · let V : Subgroup Γ := (componentMapKernel π).map γ.toMonoidHom
    have : V.Normal := Subgroup.Normal.map inferInstance _ s
    have c : IsClosed (V : Set Γ) := ((isClosed_continuousHomKer π).isCompact.image γ.continuous).isClosed
    have := isClosed_continuousHomKer π
    have : IsLie (G ⧸ componentMapKernel π) := .of_injective (desc (componentMapKernel π) π le_rfl).toMonoidHom (desc (componentMapKernel π) π le_rfl).continuous (QuotientGroup.kerLift_injective π.toMonoidHom)
    let δ := desc (componentMapKernel π) ((proj V).comp γ) fun g m => (QuotientGroup.eq_one_iff _).2 ⟨g, m, rfl⟩
    have : IsLie (Γ ⧸ V) := .of_surjective δ.toMonoidHom δ.continuous (QuotientGroup.forall_mk.2 fun x => (s x).elim fun g e => ⟨QuotientGroup.mk g, e ▸ rfl⟩)
    obtain ⟨W, w, h⟩ := IsLie.out (G := Γ ⧸ V)
    obtain ⟨O, o, oo, o1⟩ := mem_nhds_iff.1 ((proj V).continuous.tendsto' 1 1 (map_one (proj V)) w)
    obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oo o1
    have := h (U.toSubgroup.map (proj V).toMonoidHom) (by rintro _ ⟨x, m, rfl⟩; exact o (u m))
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (H₂ := V) (fun x m => (QuotientGroup.eq_one_iff x).1 ?_) U.isOpen
    exact (Subgroup.eq_bot_iff_forall _).1 this _ ⟨x, m, rfl⟩
  · obtain ⟨W, w, h⟩ := IsLie.out (G := unitaryGroup (Fin e) ℂ)
    obtain ⟨d, π, k⟩ := exists_small G (V := Subtype.val '' (ρ ⁻¹' W)) (o.isOpenMap_subtype_val.image_mem_nhds (x := (1 : H)) (ρ.continuous.tendsto' 1 1 (map_one ρ) w))
    have := h (((componentMapKernel π).subgroupOf H).map ρ.toMonoidHom) (by
      rintro _ ⟨x, m, rfl⟩
      obtain ⟨y, a, b⟩ := k m
      exact Subtype.ext b ▸ a)
    refine ⟨d, π, fun g m => ?_⟩
    obtain ⟨y, -, rfl⟩ := k m
    exact ⟨y, (Subgroup.eq_bot_iff_forall _).1 this _ ⟨y, m, rfl⟩, rfl⟩

end GeneralLinearForms.Unique
