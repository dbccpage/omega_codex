import Gln.AnabelianGeometry.CoveringTowers.Profinite.Basic
import Gln.AnabelianGeometry.CoveringTowers.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {H H' : Type*} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']

namespace IsTopologicallyFG

theorem finite_hom [IsTopologicallyFG H] [Finite H'] [T2Space H'] : Finite (H →ₜ* H') := by
  obtain ⟨S, hS, hgen⟩ := exists_finite (H := H)
  have := hS.to_subtype
  exact .of_injective (fun f (x : S) => f x) fun f f' h => DFunLike.coe_injective <|
    f.continuous.ext_on hgen f'.continuous <|
      MonoidHom.eqOn_closure (f := f.toMonoidHom) (g := f'.toMonoidHom) fun x hx => congrFun h ⟨x, hx⟩

variable (H) in
theorem exists_dense_fg [IsTopologicallyFG H] : ∃ Γ : Subgroup H, Group.FG Γ ∧ Dense (Γ : Set H) := by
  obtain ⟨S, hS, hgen⟩ := exists_finite (H := H)
  have := hS.to_subtype
  exact ⟨.closure S, inferInstance, hgen⟩

theorem of_fg_of_denseRange {Γ : Type*} [Group Γ] [Group.FG Γ] (f : Γ →* H) (hf : DenseRange f) :
    IsTopologicallyFG H := by
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.1 ‹Group.FG Γ›
  refine ⟨f '' S, hS.image f, ?_⟩
  rwa [TopologicallyGenerates, ← f.map_closure, hgen, ← f.range_eq_map]

theorem finite_of_isMulTorsion [IsTopologicallyFG H] [T1Space H] (hc : ∀ x y : H, x * y = y * x)
    (h : IsMulTorsion H) : Finite H := by
  obtain ⟨Γ, _, hΓ⟩ := exists_dense_fg H
  let _ : CommGroup H := { mul_comm := hc }
  have hfin : (Γ : Set H).Finite := CommGroup.finite_of_fg_isMulTorsion Γ (h.subgroup Γ)
  rwa [← hfin.isClosed.closure_eq, hΓ.closure_eq, Set.finite_univ_iff] at hfin

variable [IsTopologicalGroup H] [CompactSpace H] {U : Subgroup H}

theorem of_isOpen [IsTopologicallyFG H] (hU : IsOpen (U : Set H)) : IsTopologicallyFG U := by
  obtain ⟨Γ, _, hΓ⟩ := exists_dense_fg H
  have := U.quotient_finite_of_isOpen hU
  have := U.finiteIndex_of_finite_quotient
  exact of_fg_of_denseRange (Γ := U.subgroupOf Γ) (Γ.subtype.subgroupComap U) <|
    (hΓ.preimage hU.isOpenMap_subtype_val).mono fun x hx => ⟨⟨⟨x, hx⟩, x.2⟩, rfl⟩

variable [TotallyDisconnectedSpace H] [IsTopologicallyFG H]

theorem injective_of_surjective (f : H →ₜ* H) (hf : Function.Surjective f) : Function.Injective f := by
  refine (injective_iff_map_eq_one f).2 fun x hx => Profinite.eq_one_of_forall_mem fun N => ?_
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := QuotientGroup.discreteTopology N.isOpen
  have := finite_hom (H := H) (H' := H ⧸ N.toSubgroup)
  obtain ⟨φ, hφ⟩ := Finite.surjective_of_injective (f := fun φ : H →ₜ* H ⧸ N.toSubgroup => φ.comp f)
    (fun _ _ h => ContinuousMonoidHom.ext (hf.forall.2 (DFunLike.congr_fun h)))
    (Profinite.quotientMap N.toSubgroup)
  exact (QuotientGroup.eq_one_iff (N := N.toSubgroup) x).1
    ((DFunLike.congr_fun hφ x).symm.trans ((congrArg φ hx).trans (map_one φ)))

theorem injective_of_surjective_of_surjective (f : H →ₜ* H') (hf : Function.Surjective f)
    (f' : H' →ₜ* H) (hf' : Function.Surjective f') : Function.Injective f :=
  .of_comp (f := f') (injective_of_surjective (f'.comp f) (hf'.comp hf))

end IsTopologicallyFG

theorem IsOpenIn.isTopologicallyFG [IsTopologicalGroup H] {U P : Subgroup H} [CompactSpace H]
    (h : IsOpenIn U P) (hP : IsClosed (P : Set H)) [IsTopologicallyFG P] : IsTopologicallyFG U :=
  have := Profinite.compactSpace_of_isClosed hP
  have := IsTopologicallyFG.of_isOpen h.isOpen
  .of_surjective (H := U.subgroupOf P) ⟨(Subgroup.subgroupOfEquivOfLe h.le).toMonoidHom,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    (Subgroup.subgroupOfEquivOfLe h.le).surjective

end MainClauses.AnabelianReciprocity.Tower
