import Gln.ForMathlib.CommutativeAlgebra.IntegralExtension.Conjugate

open IntermediateField Module MulAction Polynomial
open scoped Topology

theorem Normal.exists_algEquiv_comp_eq (k : Type*) {E L : Type*} [Field k] [Field E] [Field L]
    [Algebra k E] [Normal k E] (ι ι' : E →+* L)
    (agree : ι'.comp (algebraMap k E) = ι.comp (algebraMap k E)) :
    ∃ τ : E ≃ₐ[k] E, ∀ x, ι (τ x) = ι' x := by
  algebraize [ι, ι.comp (algebraMap k E)]
  let φ : E →ₐ[k] L := ⟨ι', RingHom.congr_fun agree⟩
  exact ⟨φ.restrictNormal' E, φ.restrictNormal_commutes E⟩

theorem Normal.exists_algEquiv_restrict {k E L : Type*} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Normal k E] (ι : E →ₐ[k] L) (σ : L ≃ₐ[k] L) :
    ∃ τ : E ≃ₐ[k] E, ∀ x, ι (τ x) = σ (ι x) :=
  Normal.exists_algEquiv_comp_eq k (ι : E →+* L) (σ.toAlgHom.comp ι) (by ext; simp)

section Artin

variable {k F G ι : Type*} [Field k] [Field F] [Algebra k F] [Group G] [MulSemiringAction G F]

instance instIsInvariantSubtypeMemSubfieldSubfield : Algebra.IsInvariant (FixedPoints.subfield G F) F G :=
  ⟨fun x fixed ↦ ⟨⟨x, fixed⟩, rfl⟩⟩

variable [Algebra.IsInvariant k F G]

theorem FixedPoints.linearIndependent_smul [Fintype ι] {a : ι → F}
    (independent : LinearIndependent k a) : LinearIndependent F fun i (g : G) ↦ g • a i := by
  classical
  have over_fixed : LinearIndependent (FixedPoints.subfield G F) a := by
    refine Fintype.linearIndependent_iff.2 fun x relation i ↦ ?_
    choose c hc using fun i ↦ Algebra.IsInvariant.isInvariant (A := k) (x i).1 (x i).2
    have zero : c i = 0 := Fintype.linearIndependent_iff.1 independent c
      (by simpa [Algebra.smul_def, hc] using! relation) i
    exact Subtype.ext (by simp [← hc, zero])
  have on_range : LinearIndepOn F (MulAction.toFun G F) (Set.range a) := by
    simpa using FixedPoints.linearIndependent_smul_of_linearIndependent G F
      (s := Finset.univ.image a) (by simpa using over_fixed.linearIndepOn_id)
  exact (linearIndepOn_range_iff independent.injective _).1 on_range

namespace IntermediateField

variable [SMulCommClass G k F]

variable (G) in
theorem finrank_eq_index_fixingSubgroup (E : IntermediateField k F) :
    finrank k E = (_root_.fixingSubgroup G (E : Set F)).index := by
  let O := orbit G ((↑) : E → F)
  have index_eq : (_root_.fixingSubgroup G (E : Set F)).index = Nat.card O := by
    rw [Nat.card_coe_set_eq, ← index_stabilizer]
    congr 1
    ext g
    simp [_root_.mem_fixingSubgroup_iff, funext_iff]
  have subset : O ⊆ Set.range fun φ : E →ₐ[k] F ↦ ⇑φ :=
    Set.range_subset_iff.2 fun g ↦ ⟨(MulSemiringAction.toAlgHom k F g).comp E.val, rfl⟩
  rw [index_eq]
  obtain finite | infinite := O.finite_or_infinite
  · have := finite.fintype
    have rank_le_card : Module.rank k E ≤ Nat.card O := rank_le fun s independent ↦ by
      have in_F := independent.map' E.val.toLinearMap (LinearMap.ker_eq_bot.2 E.val.injective)
      have functions : LinearIndependent F fun (x : s) (φ : O) ↦ φ.1 x :=
        .of_comp (LinearMap.funLeft F F (Set.rangeFactorization _))
          (FixedPoints.linearIndependent_smul in_F)
      simpa using functions.fintype_card_le_finrank
    have : Module.Finite k E :=
      rank_lt_aleph0_iff.1 (rank_le_card.trans_lt Cardinal.natCast_lt_aleph0)
    refine (finrank_le_of_rank_le rank_le_card).antisymm ?_
    grw [Nat.card_mono (Set.finite_range _) subset, Finite.card_range_le, card_algHom_le_finrank]
  · rw [infinite.card_eq_zero]
    exact finrank_of_not_finite fun _ ↦ infinite ((Set.finite_range _).subset subset)

theorem finrank_fixedPoints_dvd_index (H : Subgroup G) :
    finrank k (FixedPoints.intermediateField H : IntermediateField k F) ∣ H.index := by
  rw [finrank_eq_index_fixingSubgroup G]
  exact Subgroup.index_dvd_of_le fun h mem x ↦ x.2 ⟨h, mem⟩

variable (k G) in
theorem finrank_adjoin_eq_ncard_orbit (x : ι → F) :
    finrank k (adjoin k (Set.range x)) = (orbit G x).ncard := by
  rw [finrank_eq_index_fixingSubgroup G, ← index_stabilizer]
  congr 1
  ext g
  simp [_root_.mem_fixingSubgroup_iff, forall_mem_adjoin_smul_eq_self_iff, funext_iff]

variable (k) in
theorem finrank_adjoin_le_card_of_forall_smul_mem {x : ι → F} {S : Finset (ι → F)}
    (mem : ∀ g : G, g • x ∈ S) :
    FiniteDimensional k (adjoin k (Set.range x)) ∧ finrank k (adjoin k (Set.range x)) ≤ S.card := by
  have subset : orbit G x ⊆ S := Set.range_subset_iff.2 mem
  refine ⟨.of_finrank_pos ?_, ?_⟩ <;> rw [finrank_adjoin_eq_ncard_orbit k G]
  · exact (Set.ncard_pos (S.finite_toSet.subset subset)).2 (nonempty_orbit x)
  · simpa using Set.ncard_le_ncard subset

end IntermediateField

end Artin

section Correspondence

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem IsIntegral.eventually_algEquiv_apply_eq {x : F} (hx : IsIntegral k x) :
    ∀ᶠ σ : Gal(F/k) in 𝓝 1, σ x = x :=
  (krullTopology_mem_nhds_one_iff k F _).mpr
    ⟨.adjoin k {x}, IntermediateField.adjoin.finiteDimensional hx,
      fun _ hσ => hσ ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩⟩

theorem AlgEquiv.finiteIndex_of_isOpen [Algebra.IsInvariant k F Gal(F/k)] {H : Subgroup Gal(F/k)}
    (isOpen : IsOpen (H : Set Gal(F/k))) : H.FiniteIndex := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff k F _).1 (isOpen.mem_nhds H.one_mem)
  have : E.fixingSubgroup.FiniteIndex :=
    ⟨(finrank_pos.trans_eq (E.finrank_eq_index_fixingSubgroup Gal(F/k))).ne'⟩
  exact Subgroup.finiteIndex_of_le le

theorem IntermediateField.fixingSubgroup_fixedField_of_isOpen [CharZero k] {H : Subgroup Gal(F/k)}
    (isOpen : IsOpen (H : Set Gal(F/k))) : (fixedField H).fixingSubgroup = H := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff k F _).1 (isOpen.mem_nhds H.one_mem)
  obtain ⟨a, generates : k⟮a⟯ = ⊤⟩ := Field.exists_primitive_element k E
  have integral : IsIntegral k a.1 := isIntegral_iff.1 (.of_finite k a)
  rw [← lift_top k E, ← generates, lift_adjoin_simple] at le
  refine ((le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl).antisymm' fun σ hσ ↦ ?_
  obtain ⟨h, eq : σ a = h.1 a⟩ := RingHom.exists_apply_eq_apply_smul (f := .id F) (f' := σ)
    (fun c fixed ↦ hσ ⟨c, fixed⟩) (integral.finite_orbit H)
  have fixes : ∀ x ∈ k⟮a.1⟯, (h.1⁻¹ * σ) • x = x :=
    (forall_mem_adjoin_smul_eq_self_iff k _).2 (by simpa using h.1.symm_apply_eq.2 eq)
  have quotient_mem : h.1⁻¹ * σ ∈ H := le fun x ↦ fixes x x.2
  simpa using H.mul_mem h.2 quotient_mem

end Correspondence
