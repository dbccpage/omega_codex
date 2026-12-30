import Gln.ForMathlib.CommutativeAlgebra.Affine.Nullstellensatz

open Function Set
open scoped MatrixGroups

open scoped Pointwise in
theorem Subgroup.le_closure_of_isPreconnected {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {Γ : Subgroup G} {S U : Set X} (hS : IsPreconnected S)
    (hU : IsOpen U) (covers : S ⊆ ⋃ γ ∈ Γ, γ • U) (meets : ∀ γ ∈ Γ, (S ∩ γ • U).Nonempty) :
    Γ ≤ closure {γ ∈ Γ | (γ • U ∩ U).Nonempty} := fun γ hγ ↦ by_contra fun off ↦ by
  set N := closure {γ ∈ Γ | (γ • U ∩ U).Nonempty}
  let V (P : Set G) := ⋃ δ ∈ ↑Γ ∩ P, δ • U
  have isOpen (P) : IsOpen (V P) := isOpen_biUnion fun δ _ ↦ hU.smul δ
  have cover : S ⊆ V N ∪ V Nᶜ := by rwa [← biUnion_union, inter_union_compl]
  have meets' {P δ} (hδ : δ ∈ Γ) (mem : δ ∈ P) : (S ∩ V P).Nonempty :=
    (meets δ hδ).mono (inter_subset_inter_right _ (subset_biUnion_of_mem (u := (· • U)) ⟨hδ, mem⟩))
  obtain ⟨z, -, inside, outside⟩ :=
    hS _ _ (isOpen _) (isOpen _) cover (meets' (one_mem _) N.one_mem) (meets' hγ off)
  obtain ⟨α, ⟨hα, α_mem⟩, near : z ∈ α • U⟩ := mem_iUnion₂.1 inside
  obtain ⟨β, ⟨hβ, β_off⟩, near' : z ∈ β • U⟩ := mem_iUnion₂.1 outside
  have overlap : α⁻¹ • z ∈ (α⁻¹ * β) • U ∩ U :=
    ⟨by simpa [mul_smul], mem_smul_set_iff_inv_smul_mem.1 near⟩
  exact β_off ((N.mul_mem_cancel_left (inv_mem α_mem)).1
    (subset_closure ⟨mul_mem (inv_mem hα) hβ, _, overlap⟩))

namespace Group

variable {G : Type} [Group G]

theorem residuallyFinite_of_injective_matrix [FG G] {n K : Type} [Fintype n] [DecidableEq n]
    [Field K] (ρ : G →* Matrix n n K) (injective : Injective ρ) : ResiduallyFinite G := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{0, 0} fun g ne ↦ ?_
  obtain ⟨i, j, ne⟩ : ∃ i j, (ρ g - 1) i j ≠ 0 := by
    simpa [← Matrix.ext_iff, sub_eq_zero] using (map_ne_one_iff ρ injective).2 ne
  obtain ⟨F, generates, finite⟩ := Monoid.fg_iff.1 (fg_iff_monoid_fg.1 ‹FG G›)
  let S := Algebra.adjoin ℤ (⋃ δ ∈ F, range (uncurry (ρ δ)))
  have : Algebra.FiniteType ℤ S := .adjoin_of_finite (finite.biUnion fun _ _ ↦ finite_range _)
  have entries : ⊤ ≤ S.toSubring.matrix.toSubmonoid.comap ρ := generates ▸ Submonoid.closure_le.2
    fun δ hδ i j ↦ Algebra.subset_adjoin (mem_biUnion hδ ⟨(i, j), rfl⟩)
  let lift : G →* Matrix n n S :=
    { toFun δ := .of fun i j ↦ ⟨ρ δ i j, entries (Submonoid.mem_top δ) i j⟩
      map_one' := by
        simp [← Matrix.ext_iff, Subtype.ext_iff, Matrix.one_apply, apply_ite Subtype.val]
      map_mul' := by simp [← Matrix.ext_iff, Subtype.ext_iff, Matrix.mul_apply] }
  replace ne : (lift g - 1) i j ≠ 0 := by
    simpa [lift, Subtype.ext_iff, Matrix.one_apply, apply_ite Subtype.val] using ne
  obtain ⟨k, _, π, _, ne⟩ := exists_ringHom_finite ne
  refine ⟨GL n k, inferInstance, inferInstance, (π.mapMatrix.toMonoidHom.comp lift).toHomUnits,
    fun one ↦ ne ?_⟩
  rw [Matrix.sub_apply, π.map_sub, sub_eq_zero]
  simpa [Matrix.one_apply] using congr($one i j)

end Group

theorem MulAut.residuallyFinite (Λ : Type) [Group Λ] [Group.FG Λ] [Group.ResiduallyFinite Λ] :
    Group.ResiduallyFinite (MulAut Λ) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0, 0} fun g hg ↦ ?_
  obtain ⟨γ, ne⟩ : ∃ γ, g⁻¹ γ ≠ γ := DFunLike.ne_iff.1 (inv_ne_one.2 hg)
  obtain ⟨N, apart⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ ne
  let Q := Λ ⧸ N.toSubgroup
  obtain ⟨F, generates, finite⟩ := Group.fg_iff.1 ‹Group.FG Λ›
  have := finite.to_subtype
  have : Finite (Λ →* Q) := .of_injective (fun φ ↦ F.domRestrict φ) fun _ _ eq ↦
    MonoidHom.eq_of_eqOn_dense generates (domRestrict_eq_domRestrict_iff.1 eq)
  let : MulAction (MulAut Λ) (Λ →* Q) :=
    { smul g φ := φ.comp g⁻¹.toMonoidHom, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  exact ⟨_, inferInstance, inferInstance, MulAction.toPermHom _ (Λ →* Q),
    fun one ↦ apart congr($one (QuotientGroup.mk' _) γ)⟩

theorem MulAut.countable (Λ : Type) [Group Λ] [Group.FG Λ] : Countable (MulAut Λ) := by
  obtain ⟨F, _, π, onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 ‹Group.FG Λ›
  have := onto.countable
  refine Function.Injective.countable (f := fun (g : MulAut Λ) a ↦ g (π (.of a))) fun g g' eq ↦ ?_
  have same : g.toMonoidHom.comp π = g'.toMonoidHom.comp π := FreeGroup.ext_hom _ _ (congrFun eq)
  exact MulEquiv.ext (onto.forall.2 (DFunLike.congr_fun same))

theorem Group.exists_seq_finiteIndexNormalSubgroup (G : Type*) [Group G] [Countable G]
    [Group.ResiduallyFinite G] : ∃ N : ℕ → FiniteIndexNormalSubgroup G, ∀ g ≠ 1, ∃ j, g ∉ N j := by
  obtain ⟨e, onto⟩ := exists_surjective_nat G
  have : Nonempty (FiniteIndexNormalSubgroup G) := ⟨.ofSubgroup ⊤⟩
  choose! N avoids using exists_finiteIndexNormalSubgroup_notMem (G := G)
  exact ⟨N ∘ e, onto.forall.2 fun j ne ↦ ⟨j, avoids _ ne⟩⟩
