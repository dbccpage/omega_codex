import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ArtinTheorem

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois Topology

variable {M KK G : Type} [Field M] [Field KK] [Algebra M KK] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {af : G →* RingAut KK}

theorem continuous_of_isLocallyConstant_action [T2Space G] {X : Type} [TopologicalSpace X] (hi : Function.Injective af)
    (hO : ∀ z : KK, IsOpen {f : G | af f z = z}) (g : X → G)
    (h : ∀ z : KK, IsLocallyConstant fun x => af (g x) z) : Continuous g := by
  letI : TopologicalSpace KK := ⊥
  haveI : DiscreteTopology KK := ⟨rfl⟩
  have hl : ∀ z : KK, IsLocallyConstant fun f : G => af f z := fun z => by
    refine (IsLocallyConstant.iff_exists_open _).2 fun f => ⟨{f' | af (f⁻¹ * f') z = z}, ?_, ?_, ?_⟩
    · exact (hO z).preimage (continuous_const.mul continuous_id)
    · show af (f⁻¹ * f) z = z
      rw [inv_mul_cancel, ringAutAction_one_apply]
    · intro f' hf'
      have h1 : af (f⁻¹ * f') z = z := hf'
      calc af f' z = af f (af (f⁻¹ * f') z) := by rw [← ringAutAction_mul_apply₂, mul_inv_cancel_left]
        _ = af f z := by rw [h1]
  let Φ : G → (KK → KK) := fun f z => af f z
  have hc : Continuous Φ := continuous_pi fun z => (hl z).continuous
  have hj : Function.Injective Φ := fun a b hab => hi (RingEquiv.ext fun z => congrFun hab z)
  rw [(hc.isClosedEmbedding hj).isInducing.continuous_iff]
  exact continuous_pi fun z => (h z).continuous

omit [CompactSpace G] in
theorem isLocallyConstant_orbit_map₂ (hO : ∀ z : KK, IsOpen {f : G | af f z = z}) (z : KK) :
    IsLocallyConstant fun f : G => af f z := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun f => ⟨{f' | af (f⁻¹ * f') z = z}, ?_, ?_, ?_⟩
  · exact (hO z).preimage (continuous_const.mul continuous_id)
  · show af (f⁻¹ * f) z = z
    rw [inv_mul_cancel, ringAutAction_one_apply]
  · intro f' hf'
    have h1 : af (f⁻¹ * f') z = z := hf'
    calc af f' z = af f (af (f⁻¹ * f') z) := by rw [← ringAutAction_mul_apply₂, mul_inv_cancel_left]
      _ = af f z := by rw [h1]

theorem exists_mem_closed_subgroup_eq_of_fixes (hO : ∀ z : KK, IsOpen {f : G | af f z = z}) (V : Subgroup G) (hV : IsClosed (V : Set G))
    (t : RingAut KK) (ht : ∀ z : KK, (∀ d ∈ V, af d z = z) → t z = z) : ∃ d ∈ V, af d = t := by
  haveI : CompactSpace V := isCompact_iff_compactSpace.1 hV.isCompact
  let L : Subfield KK :=
    { carrier := {z | ∀ d ∈ V, af d z = z}
      mul_mem' := fun ha hb d hd => by rw [map_mul, ha d hd, hb d hd]
      one_mem' := fun d _ => map_one _
      add_mem' := fun ha hb d hd => by rw [map_add, ha d hd, hb d hd]
      zero_mem' := fun d _ => map_zero _
      neg_mem' := fun ha d hd => by rw [map_neg, ha d hd]
      inv_mem' := fun a ha d hd => by rw [map_inv₀, ha d hd] }
  obtain ⟨d, hd⟩ := exists_group_element_eq_algEquiv (M := L) (af := af.comp V.subtype)
    (fun z => (hO z).preimage continuous_subtype_val)
    (fun z hz => ⟨⟨z, fun d hd => hz ⟨d, hd⟩⟩, rfl⟩) (fun f m => m.2 f.1 f.2)
    (AlgEquiv.ofRingEquiv (f := t) fun m => ht m.1 m.2)
  exact ⟨d.1, d.2, RingEquiv.ext hd⟩

theorem finrank_fixedField_open_eq_index (hi : Function.Injective af) (hO : ∀ z : KK, IsOpen {f : G | af f z = z})
    (hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK))
    (hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m)
    (V : Subgroup G) (hV : IsOpen (V : Set G)) (L : IntermediateField M KK)
    (hL : ∀ z : KK, z ∈ L ↔ ∀ d ∈ V, af d z = z) :
    FiniteDimensional M L ∧ Module.finrank M L = V.index := by
  haveI := isGalois_of_isOpen_stabiliser hO hF
  have hs : Function.Surjective (actionToAlgEquiv hM) := fun δ => by
    obtain ⟨f, hf⟩ := exists_group_element_eq_algEquiv hO hF hM δ
    exact ⟨f, AlgEquiv.ext hf⟩
  have hc : L.fixingSubgroup.comap (actionToAlgEquiv hM) = V := by
    ext f
    rw [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h => ?_, fun h x hx => (hL x).1 hx f h⟩
    obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes hO V (V.isClosed_of_isOpen hV) (af f) fun z hz => h z ((hL z).2 hz)
    exact hi e ▸ hd
  have hx : L.fixingSubgroup.index = V.index := by
    rw [← hc, Subgroup.index_comap_of_surjective _ hs]
  have hr : Module.finrank M L = V.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hx]
  haveI : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
  refine ⟨Module.finite_of_finrank_pos ?_, hr⟩
  rw [hr]
  exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

theorem exists_mulAut_of_preserves_fixedField (hi : Function.Injective af) (hO : ∀ z : KK, IsOpen {f : G | af f z = z}) (t : RingAut KK)
    (ht : ∀ z : KK, (∀ d : G, af d (t z) = t z) ↔ ∀ d : G, af d z = z) :
    ∃ κ : MulAut G, ∀ (d : G) (z : KK), t (af d z) = af (κ d) (t z) := by
  have key : ∀ s : RingAut KK, (∀ z : KK, (∀ d : G, af d (s z) = s z) → ∀ d : G, af d z = z) →
      ∀ d : G, ∃ d' : G, ∀ z : KK, s (af d z) = af d' (s z) := fun s hs d => by
    obtain ⟨d', -, e⟩ := exists_mem_closed_subgroup_eq_of_fixes hO ⊤ isClosed_univ (s * af d * s⁻¹) fun z hz => by
      have h1 : s (s.symm z) = z := s.apply_symm_apply z
      have := hs (s.symm z) (fun d => by rw [h1]; exact hz d trivial) d
      show s (af d (s.symm z)) = z
      rw [this, h1]
    refine ⟨d', fun z => ?_⟩
    rw [e]
    show _ = s (af d (s.symm (s z)))
    rw [s.symm_apply_apply]
  choose a ha using key t fun z => (ht z).1
  choose b hb using key t.symm fun z hz => by
    have := (ht (t.symm z)).2 hz
    rwa [t.apply_symm_apply] at this
  have ext : ∀ x y : G, (∀ z : KK, af x (t z) = af y (t z)) → x = y := fun x y h =>
    hi (RingEquiv.ext fun z => by obtain ⟨w, rfl⟩ := t.surjective z; exact h w)
  refine ⟨⟨⟨a, b, fun d => ?_, fun d => ?_⟩, fun x y => ?_⟩, ha⟩
  · refine hi (RingEquiv.ext fun z => ?_)
    have := hb (a d) (t z)
    rw [← ha, t.symm_apply_apply, t.symm_apply_apply] at this
    exact this.symm
  · refine ext _ _ fun z => ?_
    have := hb d (t z)
    rw [t.symm_apply_apply] at this
    rw [← ha, ← this, t.apply_symm_apply]
  · refine ext _ _ fun z => ?_
    show af (a (x * y)) (t z) = af (a x * a y) (t z)
    rw [← ha, ringAutAction_mul_apply₂, ringAutAction_mul_apply₂, ← ha, ← ha]

end ProPGrothendieck
