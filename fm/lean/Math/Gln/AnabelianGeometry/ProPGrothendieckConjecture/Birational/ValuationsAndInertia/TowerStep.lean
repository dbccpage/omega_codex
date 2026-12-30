import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem isSubnormalUpToFiniteIndex_succ_fixingSubgroup (k M L Ω : Type) [Field k] [CharZero k] [Field M] [Field L] [Field Ω] [Algebra M L] [Algebra L Ω] [Algebra M Ω] [IsScalarTower M L Ω] [IsAlgClosure M Ω]
    [Algebra k M] [Algebra k Ω] [IsScalarTower k M Ω] [Algebra.IsAlgebraic k M] [Algebra k L] [IsScalarTower k L Ω] (h : IsGalois M L ∨ FiniteDimensional M L) {n : ℕ}
    (s : IsSubnormalUpToFiniteIndex n (IsScalarTower.toAlgHom k M Ω).fieldRange.fixingSubgroup) : IsSubnormalUpToFiniteIndex (n + 1) (IsScalarTower.toAlgHom k L Ω).fieldRange.fixingSubgroup := by
  have : CharZero M := charZero_of_injective_ringHom (algebraMap k M).injective
  have : IsAlgClosure k Ω := ⟨IsAlgClosure.isAlgClosed M, .trans k M Ω⟩
  have : IsGalois k Ω := {}
  have : IsGalois M Ω := {}
  let φ : (IsScalarTower.toAlgHom k M Ω).fieldRange.fixingSubgroup →* (Ω ≃ₐ[M] Ω) :=
    ⟨⟨fun g => .ofRingEquiv (f := g.1.toRingEquiv) fun x => g.2 ⟨_, x, rfl⟩, rfl⟩, fun _ _ => rfl⟩
  have e : (IsScalarTower.toAlgHom k L Ω).fieldRange.fixingSubgroup.subgroupOf _ = (IsScalarTower.toAlgHom M L Ω).fieldRange.fixingSubgroup.comap φ :=
    Subgroup.ext fun g => ⟨fun a x => a ⟨x.1, x.2⟩, fun a x => a ⟨x.1, x.2⟩⟩
  have i := (IsScalarTower.toAlgHom M L Ω).equivFieldRange
  refine ⟨InfiniteGalois.fixingSubgroup_isClosed _, _, IntermediateField.fixingSubgroup_antitone ?_, h.symm.imp (fun h => ?_) fun h => ?_, s⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap M L x, (IsScalarTower.algebraMap_apply M L Ω x).symm⟩
  · have := h
    have := i.toLinearEquiv.finiteDimensional
    have : (IsScalarTower.toAlgHom M L Ω).fieldRange.fixingSubgroup.FiniteIndex := ⟨by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
    rw [Subgroup.relIndex, e, Subgroup.index_comap]
    exact Subgroup.FiniteIndex.index_ne_zero
  · have := h
    have := IsGalois.of_algEquiv i
    rw [e]
    exact ((InfiniteGalois.normal_iff_isGalois _).2 this).comap _
theorem auxiliary_proposition_holds : TowerGivesGroupChain := by
  intro k L Ω _ _ _ _ _ _ n h
  induction n generalizing L with
  | zero =>
    obtain ⟨_, h⟩ := h
    let : Algebra k Ω := ((algebraMap L Ω).comp (algebraMap k L)).toAlgebra
    have : IsScalarTower k L Ω := .of_algebraMap_eq fun _ => rfl
    have : IsAlgClosure k Ω := ⟨IsAlgClosure.isAlgClosed L, .trans k L Ω⟩
    refine ⟨_, _, inferInstance, inferInstance, isSubnormalUpToFiniteIndex_succ_fixingSubgroup k k L Ω (.inr h) (eq_top_iff.2 ?_)⟩
    rintro g - ⟨_, x, rfl⟩
    exact g.commutes x
  | succ n ih =>
    obtain ⟨M, _, _, h, t⟩ := h
    let : Algebra M Ω := ((algebraMap L Ω).comp (algebraMap M L)).toAlgebra
    have : IsScalarTower M L Ω := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic M L := h.elim (fun _ => inferInstance) fun _ => inferInstance
    have : IsAlgClosure M Ω := ⟨IsAlgClosure.isAlgClosed L, .trans M L Ω⟩
    obtain ⟨_, _, _, _, s⟩ := ih M t
    let : Algebra k L := ((algebraMap M L).comp (algebraMap k M)).toAlgebra
    have : IsScalarTower k M L := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k L Ω := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply k M Ω x
    exact ⟨_, _, inferInstance, .trans k M L, isSubnormalUpToFiniteIndex_succ_fixingSubgroup k M L Ω h s⟩
end ProPGrothendieck.Birational₂
