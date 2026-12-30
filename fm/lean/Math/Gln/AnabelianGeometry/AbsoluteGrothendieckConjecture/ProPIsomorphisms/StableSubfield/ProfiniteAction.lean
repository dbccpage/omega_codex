import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.FreeSystem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.InvariantCoordinate

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
open scoped IntermediateField
noncomputable section

theorem finite_orbit_of_open_subgroup_fixes {F R : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [Field R]
    (ac : F →* RingAut R) (z : R) (N : Subgroup F) (hN : IsOpen (N : Set F)) (hz : ∀ d ∈ N, ac d z = z) :
    (Set.range fun d => ac d z).Finite := by
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hN
  refine (Set.finite_range (fun q : F ⧸ N => ac (Quotient.out q) z)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(d : F ⧸ N), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N d
  show ac (Quotient.out (QuotientGroup.mk d)) z = _
  rw [hh, map_mul, RingAut.mul_apply, hz _ h.2]

theorem isGalois_and_exists_surjective_of_action {F M R : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [Field M] [CharZero M] [Field R] [Algebra M R] (ac : F →* RingAut R)
    (ho : ∀ z, ∃ N : Subgroup F, IsOpen (N : Set F) ∧ ∀ d ∈ N, ac d z = z)
    (hf : ∀ z, (∀ d, ac d z = z) ↔ z ∈ Set.range (algebraMap M R)) :
    IsGalois M R ∧ ∃ φ : F →* (R ≃ₐ[M] R), (∀ d z, φ d z = ac d z) ∧ Continuous φ ∧ Function.Surjective φ := by
  have hn : Normal M R := GA.normal_of_finite_orbits_of_fixed_mem_range ac (fun z => by
    obtain ⟨N, h1, h2⟩ := ho z
    exact finite_orbit_of_open_subgroup_fixes ac z N h1 h2) fun z hz => (hf z).1 hz
  have hg : IsGalois M R := IsGalois.mk
  let φ : F →* (R ≃ₐ[M] R) := MonoidHom.mk'
    (fun d => AlgEquiv.ofRingEquiv (f := ac d) fun x => (hf _).2 ⟨x, rfl⟩ d) fun d d' => AlgEquiv.ext fun z => by
      show ac (d * d') z = ac d (ac d' z)
      rw [map_mul]; rfl
  have hφ : ∀ d z, φ d z = ac d z := fun _ _ => rfl
  have hc : Continuous φ := by
    apply continuous_of_continuousAt_one φ
    rw [ContinuousAt, map_one]
    intro U hU
    obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).mp hU
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := M) (M := E)
    choose N hN hfix using fun i => ho ((s i : E) : R)
    have hO : IsOpen (⋂ i, (N i : Set F)) := isOpen_iInter_of_finite hN
    refine Filter.mem_map.mpr (Filter.mem_of_superset (hO.mem_nhds (Set.mem_iInter.2 fun i => (N i).one_mem))
      fun d hd => hEU ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have e : ((φ d).toLinearMap.comp E.val.toLinearMap : E →ₗ[M] R) = E.val.toLinearMap :=
      LinearMap.ext_on_range hs fun i => hfix i d (Set.mem_iInter.1 hd i)
    exact congrArg (fun f => f (⟨x, hx⟩ : E)) e
  refine ⟨hg, φ, hφ, hc, ?_⟩
  have : T2Space (R ≃ₐ[M] R) := krullTopology_t2
  have hcl : IsClosed (φ.range : Set (R ≃ₐ[M] R)) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range hc).isClosed
  let H : ClosedSubgroup (R ≃ₐ[M] R) := ⟨φ.range, hcl⟩
  have hb : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [IntermediateField.mem_fixedField_iff] at hx
    rw [IntermediateField.mem_bot]
    exact (hf x).1 fun d => hx _ ⟨d, rfl⟩
  have h := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hb, IntermediateField.fixingSubgroup_bot] at h
  intro σ
  have hσ : σ ∈ H.toSubgroup := h ▸ Subgroup.mem_top σ
  exact hσ

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
