import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part18

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {E Γ C : Type} [Group E] [TopologicalSpace E] [Pf E] [Group Γ] [Field C] [DecidableEq C] (f : Γ →* E) (π : Γ →* RingAut C)
def elementsOverFixing (W : OpenNormalSubgroup E) (J : Finset C) : Set Γ := {γ | f γ ∈ W.toSubgroup ∧ ∀ z ∈ J, π γ z = z}
@[instance_reducible]
def j3F : GroupFilterBasis Γ where
  sets := {S | ∃ W J, S = elementsOverFixing f π W J}
  nonempty := let ⟨W, _⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E) isOpen_univ (Set.mem_univ 1); ⟨_, W, ∅, rfl⟩
  inter_sets := by
    rintro _ _ ⟨W, J, rfl⟩ ⟨W', J', rfl⟩
    exact ⟨_, ⟨W ⊓ W', J ∪ J', rfl⟩, fun γ h => ⟨⟨h.1.1, fun z hz => h.2 z (Finset.mem_union_left _ hz)⟩, ⟨h.1.2, fun z hz => h.2 z (Finset.mem_union_right _ hz)⟩⟩⟩
  one' := by
    rintro _ ⟨W, J, rfl⟩
    exact ⟨by rw [map_one]; exact one_mem _, fun z _ => by rw [map_one]; rfl⟩
  mul' := by
    rintro _ ⟨W, J, rfl⟩
    refine ⟨_, ⟨W, J, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨by rw [map_mul]; exact mul_mem ha.1 hb.1, fun z hz => by rw [map_mul, RingAut.mul_apply, hb.2 z hz, ha.2 z hz]⟩
  inv' := by
    rintro _ ⟨W, J, rfl⟩
    refine ⟨_, ⟨W, J, rfl⟩, fun a ha => ⟨?_, fun z hz => ?_⟩⟩
    · change f a⁻¹ ∈ W.toSubgroup
      rw [map_inv]
      exact inv_mem ha.1
    · change π a⁻¹ z = z
      rw [map_inv]
      exact (π a).injective (by rw [← RingAut.mul_apply, mul_inv_cancel, ha.2 z hz]; rfl)
  conj' := fun x₀ => by
    rintro _ ⟨W, J, rfl⟩
    refine ⟨_, ⟨W, J.image fun z => (π x₀)⁻¹ z, rfl⟩, fun γ h => ⟨?_, fun z hz => ?_⟩⟩
    · change f (x₀ * γ * x₀⁻¹) ∈ W.toSubgroup
      rw [map_mul, map_mul, map_inv]
      exact W.isNormal'.conj_mem _ h.1 _
    · change π (x₀ * γ * x₀⁻¹) z = z
      rw [map_mul, map_mul, map_inv, RingAut.mul_apply, RingAut.mul_apply, h.2 _ (Finset.mem_image_of_mem (fun z => (π x₀)⁻¹ z) hz), ← RingAut.mul_apply, mul_inv_cancel]
      rfl

theorem exists_group_nhds_basis_stabilizers : ∃ (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ), Continuous f ∧ (∀ z, IsOpen {γ | π γ z = z}) ∧
    ∀ U ∈ 𝓝 (1 : Γ), ∃ (W : OpenNormalSubgroup E) (J : Finset C), ∀ γ, f γ ∈ W.toSubgroup → (∀ z ∈ J, π γ z = z) → γ ∈ U := by
  let t : TopologicalSpace Γ := (j3F f π).topology
  have tg : IsTopologicalGroup Γ := (j3F f π).isTopologicalGroup
  refine ⟨t, tg, continuous_of_continuousAt_one f ?_, fun z => ?_, fun U hU => ?_⟩
  · intro U hU
    rw [map_one] at hU
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
    exact Filter.mem_map.2 (Filter.mem_of_superset ((j3F f π).mem_nhds_one (U := elementsOverFixing f π W ∅) ⟨W, ∅, rfl⟩) fun γ h => (interior_subset (hW h.1) : f γ ∈ U))
  · obtain ⟨W, -⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E) isOpen_univ (Set.mem_univ 1)
    exact ((MulAction.stabilizer (RingAut C) z).comap π).isOpen_of_mem_nhds (g := 1)
      (Filter.mem_of_superset ((j3F f π).mem_nhds_one (U := elementsOverFixing f π W {z}) ⟨W, {z}, rfl⟩) fun γ h => h.2 z (Finset.mem_singleton_self z))
  · obtain ⟨_, ⟨W, J, rfl⟩, h⟩ := (j3F f π).nhds_one_hasBasis.mem_iff.1 hU
    exact ⟨W, J, fun γ a b => h ⟨a, b⟩⟩
end

theorem j3_holds : J3 := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ _ ι
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  refine ⟨padicAbsGaloisGroup_ext_of_algebraic ι, fun V => ?_⟩
  classical
  let S : Subgroup (E × RingAut (Qb p)) :=
    { carrier := {x | x.1 ∈ V ∧ ∀ y, ι (X.π x.1 y) = x.2 (ι y)}
      mul_mem' := fun {a b} ha hb => ⟨V.mul_mem ha.1 hb.1, fun y => by
        change ι (X.π (a.1 * b.1) y) = a.2 (b.2 (ι y))
        rw [map_mul, ← hb.2, ← ha.2]
        rfl⟩
      one_mem' := ⟨V.one_mem, fun y => by
        change ι (X.π 1 y) = ι y
        rw [map_one]
        rfl⟩
      inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, fun y => by
        change ι (X.π a.1⁻¹ y) = a.2⁻¹ (ι y)
        refine a.2.injective ?_
        rw [← ha.2, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, ← RingAut.mul_apply, mul_inv_cancel]
        rfl⟩ }
  obtain ⟨t, tg, cf, op, bs⟩ := exists_group_nhds_basis_stabilizers ((MonoidHom.fst E (RingAut (Qb p))).comp S.subtype) ((MonoidHom.snd E (RingAut (Qb p))).comp S.subtype)
  refine ⟨S, inferInstance, t, tg, _, _, cf, op, fun e τ => ⟨?_, fun h => ⟨⟨(e, τ), h⟩, rfl, rfl⟩⟩, fun U hU => ?_⟩
  · rintro ⟨γ, rfl, rfl⟩
    exact γ.2
  obtain ⟨W, J, h⟩ := bs U hU
  refine ⟨?_, W, W.isOpen'.mem_nhds W.one_mem', J, h⟩
  obtain ⟨J₀, hJ⟩ := exists_ringAut_extension_fixing_finset ι J
  have : FiniteDimensional K (IntermediateField.adjoin K (J₀ : Set Ω)) := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have o : IsOpen ((W : Set E) ∩ V ∩ X.π ⁻¹' ((IntermediateField.adjoin K (J₀ : Set Ω)).fixingSubgroup : Set (Ω ≃ₐ[K] Ω))) :=
    (W.isOpen'.inter V.isOpen).inter ((IntermediateField.fixingSubgroup_isOpen _).preimage X.π.continuous_toFun)
  refine Filter.mem_of_superset (o.mem_nhds ⟨⟨W.one_mem', V.one_mem⟩, by
    change X.π 1 ∈ (IntermediateField.adjoin K (J₀ : Set Ω)).fixingSubgroup
    rw [map_one]
    exact one_mem _⟩) ?_
  rintro e ⟨⟨eW, eV⟩, eF⟩
  obtain ⟨τ, t1, t2⟩ := hJ (X.π e).toRingEquiv fun y hy => eF ⟨y, IntermediateField.subset_adjoin K _ hy⟩
  exact ⟨⟨(e, τ), eV, fun y => (t1 y).symm⟩, h _ eW t2, rfl⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
