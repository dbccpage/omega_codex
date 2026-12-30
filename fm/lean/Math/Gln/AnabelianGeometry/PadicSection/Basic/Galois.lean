import Gln.AnabelianGeometry.PadicSection.Defs
import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.KrullTopology
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Curve
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y Z K : X.Cover} {σ : X.Galois} {a f : X.Ω}

theorem mem_iff_forall_fixed : f ∈ Z ↔ ∀ σ ∈ Z.fixingSubgroup, σ f = f := by
  rw [← IntermediateField.mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup]

theorem le_iff_fixingSubgroup_le : Y ≤ Z ↔ Z.fixingSubgroup ≤ Y.fixingSubgroup := by
  rw [← IntermediateField.le_iff_le, InfiniteGalois.fixedField_fixingSubgroup]

theorem mem_fixingSubgroup_sup :
    σ ∈ (Y ⊔ Z).fixingSubgroup ↔ σ ∈ Y.fixingSubgroup ∧ σ ∈ Z.fixingSubgroup := by
  rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]

theorem inv_mul_mem_fixingSubgroup_iff {σ τ : X.Galois} :
    τ⁻¹ * σ ∈ Z.fixingSubgroup ↔ ∀ f ∈ Z, σ f = τ f :=
  (Z.mem_fixingSubgroup_iff _).trans (forall₂_congr fun _ _ => τ.symm_apply_eq)

theorem mem_fixingSubgroup_adjoin {T : Set X.Ω} :
    σ ∈ (IntermediateField.adjoin X.F T).fixingSubgroup ↔ ∀ t ∈ T, σ t = t :=
  (IntermediateField.mem_fixingSubgroup_iff _ σ).trans
    (IntermediateField.forall_mem_adjoin_smul_eq_self_iff X.F σ)

theorem apply_mem_of_normal {N : X.Cover} [Normal X.F N] (σ : X.Galois) (hf : f ∈ N) : σ f ∈ N :=
  IntermediateField.normal_iff_forall_map_le'.1 ‹_› σ ⟨f, hf, rfl⟩

theorem apply_mem_sup {N : X.Cover} [Normal X.F N] (hσ : σ ∈ Z.fixingSubgroup) (hf : f ∈ Z ⊔ N) :
    σ f ∈ Z ⊔ N := by
  have : Z ⊔ N ≤ (Z ⊔ N).comap σ.toAlgHom := by
    refine sup_le (fun g hg => le_sup_left (a := Z) ?_)
      fun g hg => le_sup_right (a := Z) (apply_mem_of_normal σ hg)
    change σ g ∈ Z
    rwa [mem_iff_forall_fixed.1 hg σ hσ]
  exact this hf

instance normal_fixingSubgroup (N : X.Cover) [Normal X.F N] : N.fixingSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois N).2 {}

theorem exists_fixing_eqOn {N : X.Cover} [Normal X.F N] (hσ : σ ∈ (Z ⊓ N).fixingSubgroup) :
    ∃ τ ∈ Z.fixingSubgroup, ∀ f ∈ N, τ f = σ f := by
  have hc : IsClosed ((Z.fixingSubgroup ⊔ N.fixingSubgroup : Subgroup X.Galois) : Set X.Galois) := by
    rw [Subgroup.mul_normal]
    exact ((InfiniteGalois.fixingSubgroup_isClosed Z).isCompact.mul
      (InfiniteGalois.fixingSubgroup_isClosed N).isCompact).isClosed
  have h : σ ∈ Z.fixingSubgroup ⊔ N.fixingSubgroup :=
    (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hc⟩).le fun g => hσ ⟨g,
      mem_iff_forall_fixed.2 fun τ hτ => g.2 ⟨τ, Subgroup.mem_sup_left hτ⟩,
      mem_iff_forall_fixed.2 fun τ hτ => g.2 ⟨τ, Subgroup.mem_sup_right hτ⟩⟩
  obtain ⟨τ, hτ, ν, hν, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
  exact ⟨τ, hτ, fun g hg => congrArg τ (hν ⟨g, hg⟩).symm⟩

theorem sup_inf_normal {N : X.Cover} [Normal X.F N] (hK : K ≤ N) : (Z ⊔ K) ⊓ N = Z ⊓ N ⊔ K := by
  refine le_antisymm (fun f hf => mem_iff_forall_fixed.2 fun σ hσ => ?_)
    (sup_le (inf_le_inf_right _ le_sup_left) (le_inf le_sup_right hK))
  rw [mem_fixingSubgroup_sup] at hσ
  obtain ⟨τ, hτ, h⟩ := exists_fixing_eqOn hσ.1
  rw [← h f hf.2]
  exact mem_iff_forall_fixed.1 hf.1 τ
    (mem_fixingSubgroup_sup.2 ⟨hτ, fun g => (h g (hK g.2)).trans (hσ.2 g)⟩)

theorem sup_normal_inf {N : X.Cover} [Normal X.F N] (hY : Y ≤ Z) : (Y ⊔ N) ⊓ Z = Y ⊔ Z ⊓ N := by
  refine le_antisymm (fun f hf => mem_iff_forall_fixed.2 fun σ hσ => ?_)
    (sup_le (le_inf le_sup_left hY) (le_inf (inf_le_right.trans le_sup_right) inf_le_left))
  rw [mem_fixingSubgroup_sup] at hσ
  obtain ⟨τ, hτ, h⟩ := exists_fixing_eqOn hσ.2
  have : σ⁻¹ * τ ∈ (Y ⊔ N).fixingSubgroup := mem_fixingSubgroup_sup.2
    ⟨mul_mem (inv_mem hσ.1) (le_iff_fixingSubgroup_le.1 hY hτ), inv_mul_mem_fixingSubgroup_iff.2 h⟩
  rw [← inv_mul_mem_fixingSubgroup_iff.1 this f hf.1]
  exact hτ ⟨f, hf.2⟩

theorem exists_finite_le_sup [FiniteDimensional X.F Y] (h : Y ≤ Z ⊔ K) :
    ∃ K₀ ≤ K, FiniteDimensional X.F K₀ ∧ Y ≤ Z ⊔ K₀ := by
  obtain ⟨s, rfl⟩ := IntermediateField.essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType X.F Y)
  rw [IntermediateField.sup_def, IntermediateField.adjoin_le_iff] at h
  choose T hT hs using fun f : s => IntermediateField.exists_finset_of_mem_adjoin (h f.2)
  refine ⟨.adjoin X.F ((⋃ f, (T f : Set X.Ω)) ∩ K),
    IntermediateField.adjoin_le_iff.2 Set.inter_subset_right,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    IntermediateField.adjoin_le_iff.2 fun f hf =>
      IntermediateField.adjoin_le_iff.2 (fun g hg => ?_) (hs ⟨f, hf⟩)⟩
  rcases hT _ hg with hZ | hK
  · exact le_sup_left (a := Z) hZ
  · exact le_sup_right (a := Z) (IntermediateField.subset_adjoin _ _ ⟨Set.mem_iUnion.2 ⟨_, hg⟩, hK⟩)

variable (X) in
abbrev constants : IntermediateField X.k X.Ω := algebraicClosure X.k X.Ω

@[simp] theorem apply_algebraMap (σ : X.Galois) (c : X.k) :
    σ (algebraMap X.k X.Ω c) = algebraMap X.k X.Ω c :=
  (σ.restrictScalars X.k).commutes c

theorem algebraMap_mem_cover (Z : X.Cover) (c : X.k) : algebraMap X.k X.Ω c ∈ Z :=
  (Z.restrictScalars X.k).algebraMap_mem c

@[simp] theorem isAlgebraic_apply_iff (σ : X.Galois) : IsAlgebraic X.k (σ a) ↔ IsAlgebraic X.k a :=
  isAlgebraic_algHom_iff (σ.restrictScalars X.k).toAlgHom σ.injective

theorem isAlgebraic_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : IsAlgebraic X.k a :=
  .of_pow (Nat.pos_of_ne_zero hn) (h ▸ isAlgebraic_one)

theorem exists_algebraMap_eq_of_mem_bot (h : a ∈ (⊥ : X.Cover)) (ha : IsAlgebraic X.k a) :
    ∃ c : X.k, algebraMap X.k X.Ω c = a := by
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 h
  obtain ⟨c, rfl⟩ :=
    X.isCurve.const b ((isAlgebraic_algebraMap_iff (algebraMap X.F X.Ω).injective).1 ha)
  exact ⟨c, IsScalarTower.algebraMap_apply ..⟩

theorem mem_geometric_of_isAlgebraic (ha : IsAlgebraic X.k a) : a ∈ X.geometric :=
  IntermediateField.subset_adjoin _ _ ha

theorem mem_fixingSubgroup_geometric :
    σ ∈ X.geometric.fixingSubgroup ↔ ∀ a : X.Ω, IsAlgebraic X.k a → σ a = a :=
  mem_fixingSubgroup_adjoin

theorem eqOn_geometric {σ τ : X.Galois} (h : ∀ a : X.Ω, IsAlgebraic X.k a → σ a = τ a)
    (hf : f ∈ X.geometric) : σ f = τ f :=
  inv_mul_mem_fixingSubgroup_iff.1
    (mem_fixingSubgroup_geometric.2 fun a ha => τ.symm_apply_eq.2 (h a ha)) f hf

instance isGalois_geometric : IsGalois X.F X.geometric := by
  refine (InfiniteGalois.normal_iff_isGalois _).1 ⟨fun σ hσ τ => ?_⟩
  rw [mem_fixingSubgroup_geometric] at hσ ⊢
  exact fun a ha => τ.eq_symm_apply.1 (hσ _ ((isAlgebraic_apply_iff τ⁻¹).2 ha))

variable (X) in
def restrictConstants : X.Galois →ₜ* (X.constants ≃ₐ[X.k] X.constants) where
  toMonoidHom := IntermediateField.restrictRestrictAlgEquivMapHom X.k X.constants X.F X.Ω
  continuous_toFun := continuous_of_isOpen_stabilizer _ fun a => by
    convert stabilizer_isOpen_of_isIntegral (K := X.F) (a : X.Ω) using 1
    ext σ
    exact Subtype.ext_iff.trans
      (AlgEquiv.restrictNormal_commutes (σ.restrictScalars X.k) X.constants a).congr_left

@[simp] theorem coe_restrictConstants (σ : X.Galois) (a : X.constants) :
    (X.restrictConstants σ a : X.Ω) = σ a :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars X.k) X.constants a

theorem restrictConstants_eq_iff {σ τ : X.Galois} :
    X.restrictConstants σ = X.restrictConstants τ ↔ ∀ a : X.Ω, IsAlgebraic X.k a → σ a = τ a := by
  simp only [AlgEquiv.ext_iff, Subtype.ext_iff, coe_restrictConstants, Subtype.forall,
    mem_algebraicClosure_iff]

theorem restrictConstants_eq_one : X.restrictConstants σ = 1 ↔ σ ∈ X.geometric.fixingSubgroup := by
  rw [← map_one X.restrictConstants, restrictConstants_eq_iff, mem_fixingSubgroup_geometric]
  rfl

theorem exists_restrictConstants_eq {γ : X.constants ≃ₐ[X.k] X.constants}
    (hγ : ∀ a : X.constants, (a : X.Ω) ∈ Z → γ a = a) :
    ∃ τ ∈ Z.fixingSubgroup, X.restrictConstants τ = γ := by
  let H : ClosedSubgroup (X.constants ≃ₐ[X.k] X.constants) :=
    ⟨Z.fixingSubgroup.map X.restrictConstants.toMonoidHom,
      ((InfiniteGalois.fixingSubgroup_isClosed Z).isCompact.image
        X.restrictConstants.continuous).isClosed⟩
  refine (InfiniteGalois.fixingSubgroup_fixedField H).le fun a => hγ a ?_
  exact mem_iff_forall_fixed.2 fun τ hτ =>
    (coe_restrictConstants τ a).symm.trans (congrArg Subtype.val (a.2 ⟨_, τ, hτ, rfl⟩))

variable (X) in
theorem restrictConstants_surjective : Function.Surjective X.restrictConstants := fun γ => by
  refine (exists_restrictConstants_eq (Z := ⊥) fun a ha => ?_).imp fun _ h => h.2
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_mem_bot ha (mem_algebraicClosure_iff.1 a.2)
  obtain rfl : algebraMap X.k X.constants c = a := Subtype.ext hc
  exact γ.commutes c

theorem exists_fixing_eqOn_constants (hσ : ∀ a ∈ Z, IsAlgebraic X.k a → σ a = a) :
    ∃ τ ∈ Z.fixingSubgroup, ∀ a : X.Ω, IsAlgebraic X.k a → τ a = σ a := by
  simp only [← restrictConstants_eq_iff]
  exact exists_restrictConstants_eq fun a ha =>
    Subtype.ext ((coe_restrictConstants σ a).trans (hσ a ha (mem_algebraicClosure_iff.1 a.2)))

theorem mem_fixingSubgroup_inf_geometric :
    σ ∈ (Z ⊓ X.geometric).fixingSubgroup ↔ ∀ a ∈ Z, IsAlgebraic X.k a → σ a = a := by
  refine ⟨fun h a hZ ha => h ⟨a, hZ, mem_geometric_of_isAlgebraic ha⟩, fun h f => ?_⟩
  obtain ⟨τ, hτ, e⟩ := exists_fixing_eqOn_constants h
  exact (eqOn_geometric e f.2.2).symm.trans (hτ ⟨f, f.2.1⟩)

theorem inf_geometric_le_iff : Z ⊓ X.geometric ≤ Y ↔ ∀ a ∈ Z, IsAlgebraic X.k a → a ∈ Y :=
  ⟨fun h _ hZ ha => h ⟨hZ, mem_geometric_of_isAlgebraic ha⟩,
    fun h => le_iff_fixingSubgroup_le.2 fun _ hσ =>
      mem_fixingSubgroup_inf_geometric.2 fun a hZ ha => hσ ⟨a, h a hZ ha⟩⟩

variable (X) in
def baseChange (k' : IntermediateField X.k X.constants) : X.Cover :=
  .adjoin X.F (Subtype.val '' (k' : Set X.constants))

theorem mem_fixingSubgroup_baseChange {k' : IntermediateField X.k X.constants} :
    σ ∈ (X.baseChange k').fixingSubgroup ↔ X.restrictConstants σ ∈ k'.fixingSubgroup := by
  rw [baseChange, mem_fixingSubgroup_adjoin, IntermediateField.mem_fixingSubgroup_iff]
  simp only [Set.forall_mem_image, Subtype.ext_iff, coe_restrictConstants, SetLike.mem_coe]

theorem coe_mem_baseChange {k' : IntermediateField X.k X.constants} {a : X.constants} :
    (a : X.Ω) ∈ X.baseChange k' ↔ a ∈ k' := by
  refine ⟨fun h => ?_, fun h => IntermediateField.subset_adjoin _ _ ⟨a, h, rfl⟩⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup k', IntermediateField.mem_fixedField_iff]
  intro γ hγ
  obtain ⟨σ, rfl⟩ := X.restrictConstants_surjective γ
  exact Subtype.ext ((coe_restrictConstants σ a).trans (mem_fixingSubgroup_baseChange.2 hγ ⟨a, h⟩))

theorem exists_baseChange_eq (hK : K ≤ X.geometric) : ∃ k', X.baseChange k' = K := by
  refine ⟨(K.restrictScalars X.k).comap X.constants.val,
    le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.image_subset_iff.2 fun _ h => h)) ?_⟩
  refine (le_inf le_rfl hK).trans (inf_geometric_le_iff.2 fun a h ha => ?_)
  exact (coe_mem_baseChange (a := ⟨a, mem_algebraicClosure_iff.2 ha⟩)).2 h

theorem finrank_baseChange (k' : IntermediateField X.k X.constants) :
    Module.finrank X.F (X.baseChange k') = Module.finrank X.k k' := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.finrank_eq_fixingSubgroup_index, ← k'.fixingSubgroup.index_comap_of_surjective
      (f := X.restrictConstants.toMonoidHom) X.restrictConstants_surjective]
  exact congrArg _ (Subgroup.ext fun _ => mem_fixingSubgroup_baseChange)

theorem mem_universalCover_iff : f ∈ X.universalCover ↔
    ∀ (w : ValuationSubring X.Ω) (σ : X.Galois), IsPlace X.k w → Inertial w σ → σ f = f := by
  rw [universalCover, IntermediateField.mem_fixedField_iff]
  refine ⟨fun h w σ hw hσ => h σ (Subgroup.subset_closure ⟨w, hw, hσ⟩), fun h _ hσ =>
    (Subgroup.closure_le (MulAction.stabilizer X.Galois f)).2 ?_ hσ⟩
  exact fun τ ⟨w, hw, hτ⟩ => h w τ hw hτ

theorem le_universalCover_iff : Z ≤ X.universalCover ↔
    ∀ (w : ValuationSubring X.Ω) (σ : X.Galois), IsPlace X.k w → Inertial w σ →
      σ ∈ Z.fixingSubgroup :=
  ⟨fun h w σ hw hσ f => mem_universalCover_iff.1 (h f.2) w σ hw hσ,
    fun h f hf => mem_universalCover_iff.2 fun w σ hw hσ => h w σ hw hσ ⟨f, hf⟩⟩

instance isGalois_universalCover : IsGalois X.F X.universalCover := by
  suffices Normal X.F X.universalCover from {}
  refine IntermediateField.normal_iff_forall_map_le'.2 ?_
  rintro τ _ ⟨f, hf, rfl⟩
  refine mem_universalCover_iff.2 fun w σ hw hσ => τ.symm_apply_eq.1 ?_
  have hc := carries_push τ.symm w
  refine mem_universalCover_iff.1 hf _ (τ⁻¹ * σ * τ) (hc.isPlace hw)
    ⟨fun g => (hc _).trans (hσ.1 (τ g)), fun g hg => ?_⟩
  simpa using (hc.nonunits _).2 (hσ.2 (τ g) hg)

variable (X) in
theorem geometric_le_universalCover : X.geometric ≤ X.universalCover := by
  refine le_universalCover_iff.2 fun w σ hw hσ => mem_fixingSubgroup_geometric.2 fun a ha => ?_
  refine sub_eq_zero.1 ((w.mem_nonunits_iff_or.1 (hσ.2 a (hw.mem_of_isAlgebraic ha))).resolve_right ?_)
  exact not_not.2 (hw.mem_of_isAlgebraic (((isAlgebraic_apply_iff σ).2 ha).sub ha).inv)

variable (X) in
theorem isEtale_bot : X.IsEtale ⊥ := ⟨inferInstance, bot_le⟩

theorem IsEtale.sup (hY : X.IsEtale Y) (hZ : X.IsEtale Z) : X.IsEtale (Y ⊔ Z) :=
  have := hY.finite
  have := hZ.finite
  ⟨inferInstance, sup_le hY.le hZ.le⟩

theorem IsEtale.of_le (hZ : X.IsEtale Z) (h : Y ≤ Z) : X.IsEtale Y :=
  have := hZ.finite
  ⟨.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion_injective h),
    h.trans hZ.le⟩

theorem isEtale_adjoin {T : Set X.Ω} (hT : T.Finite) (h : T ⊆ X.universalCover) :
    X.IsEtale (.adjoin X.F T) :=
  have := hT.to_subtype
  ⟨IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    IntermediateField.adjoin_le_iff.2 h⟩

theorem IsEtale.exists_isGalois (hZ : X.IsEtale Z) :
    ∃ N : X.Cover, Z ≤ N ∧ X.IsEtale N ∧ IsGalois X.F N :=
  have := hZ.finite
  ⟨IntermediateField.normalClosure X.F Z X.Ω, Z.le_normalClosure,
    ⟨inferInstance, IntermediateField.normalClosure_le_iff_of_normal.2 hZ.le⟩, inferInstance⟩

end MainClauses.AnabelianReciprocity.PadicSection.Curve
