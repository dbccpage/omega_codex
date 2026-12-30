import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Burnside
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.FieldOfModuli
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.MarkedCurves
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} (𝒳 : GenericCurve g P) (N : OpenNormalSubgroup P)

theorem moduliField_antitone : Antitone 𝒳.moduliField := fun _ _ h =>
  IntermediateField.fixedField_le (Subgroup.closure_mono fun σ => ProCurve.mapsTo_of_le (σ := σ.toRingEquiv) h)

private theorem mem_moduliField {a : 𝒳.K} : a ∈ 𝒳.moduliField N ↔
    ∀ σ : 𝒳.K ≃ₐ[Qbar] 𝒳.K, (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒳.K) (𝒳.curve.level N) → σ a = a :=
  (IntermediateField.mem_fixedField_iff ..).trans (Subgroup.closure_le (MulAction.stabilizer _ a))

private theorem le_fieldRange : 𝒳.moduliField N ≤ 𝒳.val.fieldRange := 𝒳.fieldRange_val ▸ le_iSup _ N

private theorem exists_mem (f : 𝒳.F) : ∃ N, f ∈ 𝒳.levelField N :=
  have : Nonempty (OpenNormalSubgroup P) := ⟨⊤, Subgroup.normal_top⟩
  (Set.mem_iUnion (x := 𝒳.val f)).1 ((IntermediateField.coe_iSup_of_directed 𝒳.moduliField_antitone.directed_le).le f.2)

theorem exists_subset_levelField (S : Finset 𝒳.F) : ∃ N, (S : Set 𝒳.F) ⊆ 𝒳.levelField N :=
  have : Nonempty (OpenNormalSubgroup P) := ⟨⊤, Subgroup.normal_top⟩
  Directed.exists_mem_subset_of_finset_subset_biUnion (f := fun N => (𝒳.levelField N : Set 𝒳.F))
    (Antitone.directed_le fun _ _ h _ hf => 𝒳.moduliField_antitone h hf) fun f _ => Set.mem_iUnion.2 (𝒳.exists_mem f)

theorem moduliField_le {n : ℕ} (hn : 0 < n) {A : Type} [CommRing A] [Algebra Qbar A] (W : Cover (Deck N) n A)
    (η : A →ₐ[Qbar] 𝒳.K) (j : (𝒳.curve.level N).Presentation (W.map (η : A →+* 𝒳.K))) :
    𝒳.moduliField N ≤ .adjoin Qbar (Set.range η) := fun _ ha =>
  FieldOfModuli.mem_of_forall_algEquiv _ fun σ h => (𝒳.mem_moduliField N).1 ha σ <|
    FieldOfModuli.mapsTo_of_presentation hn j fun a => h _ (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)

theorem isAlgebraic_moduliField (hg : 2 ≤ g) : Algebra.IsAlgebraic (𝒳.moduliField N) 𝒳.K :=
  have := FieldOfModuli.isAlgebraic hg ((𝒳.curve.isGeneric_level_iff N Qbar).2 𝒳.isGeneric)
  this.ringHom_of_comp_eq ((FixedPoints.subfield (FieldOfModuli.symmetries (𝒳.curve.level N)) 𝒳.K).subtype.codRestrict
    (𝒳.moduliField N) fun a => (𝒳.mem_moduliField N).2 fun σ h => a.2 ⟨σ.toRingEquiv, h⟩)
    (RingHom.id _) (RingHom.injective _) Function.surjective_id rfl

private theorem exists_generators (hg : 2 ≤ g) : ∃ S : Finset 𝒳.F, .adjoin Qbar (𝒳.val '' S) = 𝒳.moduliField N ∧
    (S : Set 𝒳.F) ⊆ 𝒳.levelField N ∧ ∀ σ : 𝒳.K ≃+* 𝒳.K, (∀ f ∈ S, σ (𝒳.val f) = 𝒳.val f) →
      (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒳.K) (𝒳.curve.level N) := by
  classical
  obtain ⟨S, hS⟩ := FieldOfModuli.exists_finset hg ((𝒳.curve.isGeneric_level_iff N Qbar).2 𝒳.isGeneric)
  have le : (S : Set 𝒳.K) ⊆ 𝒳.moduliField N := fun a ha => (𝒳.mem_moduliField N).2 fun σ h => (hS σ.toRingEquiv).1 h a ha
  have e : .adjoin Qbar S = 𝒳.moduliField N := (IntermediateField.adjoin_le_iff.2 le).antisymm fun a ha =>
    FieldOfModuli.mem_of_forall_algEquiv _ fun σ h => (𝒳.mem_moduliField N).1 ha σ <|
      (hS σ.toRingEquiv).2 fun a ha => h a (IntermediateField.subset_adjoin _ _ ha)
  obtain ⟨S, subset, rfl⟩ := (Finset.subset_set_image_iff (s := (𝒳.levelField N : Set 𝒳.F)) (t := S) (f := 𝒳.val)).1
    fun _ ha => (IntermediateField.map_comap_eq_self (𝒳.le_fieldRange N)).ge (le ha)
  exact ⟨S, by rwa [← Finset.coe_image], subset, fun σ h => (hS σ).2 (Finset.forall_mem_image.2 h)⟩

theorem mapsTo_iff_fixes (hg : 2 ≤ g) (σ : 𝒳.K ≃ₐ[Qbar] 𝒳.K) :
    (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒳.K) (𝒳.curve.level N) ↔ ∀ a ∈ 𝒳.moduliField N, σ a = a :=
  let ⟨_, _, le, hS⟩ := 𝒳.exists_generators N hg
  ⟨fun h _ ha => (𝒳.mem_moduliField N).1 ha σ h, fun h => hS σ.toRingEquiv fun _ hf => h _ (le hf)⟩

theorem fg_moduliField (hg : 2 ≤ g) : (𝒳.moduliField N).FG :=
  let ⟨S, e, _⟩ := 𝒳.exists_generators N hg
  e ▸ IntermediateField.fg_adjoin_of_finite (S.finite_toSet.image _)

theorem fg_levelField (hg : 2 ≤ g) : (𝒳.levelField N).FG :=
  (𝒳.exists_generators N hg).imp fun S h => by
    rw [levelField, ← h.1, ← IntermediateField.adjoin_map, IntermediateField.comap_map]

private theorem isAlgClosure (hg : 2 ≤ g) {L : Type} [Field L] [Algebra L 𝒳.K] (φ : 𝒳.moduliField N →+* L)
    (h : ∀ a, algebraMap L 𝒳.K (φ a) = a) : IsAlgClosure L 𝒳.K :=
  ⟨inferInstance, (𝒳.isAlgebraic_moduliField N hg).ringHom_of_comp_eq φ (RingHom.id _) φ.injective Function.surjective_id
    (RingHom.ext h)⟩

theorem exists_extension (hg : 2 ≤ g) (σ : 𝒳.F ≃+* 𝒳.F) :
    ∃ τ : 𝒳.K ≃+* 𝒳.K, ∀ f, τ (𝒳.val f) = 𝒳.val (σ f) :=
  let _ := 𝒳.val.toAlgebra
  have := 𝒳.isAlgClosure ⟨⊤, Subgroup.normal_top⟩ hg (L := 𝒳.F)
    (IntermediateField.inclusion (le_iSup 𝒳.moduliField _)).toRingHom fun _ => rfl
  ⟨IsAlgClosure.equivOfEquiv 𝒳.K 𝒳.K σ, IsAlgClosure.equivOfEquiv_algebraMap 𝒳.K 𝒳.K σ⟩

variable [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hg hP

omit [Fact p.Prime] in
theorem exists_finset_induces : ∃ S : Finset 𝒳.F, (S : Set 𝒳.F) ⊆ 𝒳.levelField N ∧
    ∀ σ : 𝒳.K ≃+* 𝒳.K, (∀ f ∈ S, σ (𝒳.val f) = 𝒳.val f) →
      ∃ α, 𝒳.curve.Induces 𝒳.curve α σ ∧ ∀ γ, γ⁻¹ * α γ ∈ N :=
  let ⟨S, _, le, hS⟩ := 𝒳.exists_generators N hg
  ⟨S, le, fun σ h => (ProCurve.mapsTo_iff hP).1 (hS σ h)⟩

theorem induces_refl_iff (σ : 𝒳.K ≃ₐ[Qbar] 𝒳.K) :
    𝒳.curve.Induces 𝒳.curve (.refl P) σ.toRingEquiv ↔ ∀ f, σ (𝒳.val f) = 𝒳.val f := by
  refine (ProCurve.induces_refl_iff hP hg).trans <| (forall_congr' fun N => 𝒳.mapsTo_iff_fixes N hg σ).trans
    ⟨fun h f => (𝒳.exists_mem f).elim (h · _), fun h N a ha => ?_⟩
  obtain ⟨f, rfl⟩ := 𝒳.le_fieldRange N ha
  exact h f

theorem exists_restriction {α : P ≃ₜ* P} {τ : 𝒳.K ≃+* 𝒳.K} (h : 𝒳.curve.Induces 𝒳.curve α τ) :
    ∃ σ : 𝒳.F ≃+* 𝒳.F, ∀ f, τ (𝒳.val f) = 𝒳.val (σ f) := by
  have key {α τ} (h : 𝒳.curve.Induces 𝒳.curve α τ) {a} (ha : a ∈ ⨆ N, 𝒳.moduliField N) : τ a ∈ ⨆ N, 𝒳.moduliField N := by
    refine FieldOfModuli.mem_of_forall_algEquiv _ fun σ hσ => τ.symm_apply_eq.1 ?_
    obtain ⟨_, hτ⟩ := Transfer.exists_constants τ
    have conj := (h.trans ((𝒳.induces_refl_iff hg hP σ).2 fun f => hσ _ f.2)).trans h.symm
    rw [show (α.trans (.refl P)).trans α.symm = .refl P from α.self_trans_symm] at conj
    exact (𝒳.induces_refl_iff hg hP (.ofRingEquiv (f := (τ.trans σ.toRingEquiv).trans τ.symm)
      (by simp [τ.symm_apply_eq, hτ]))).1 conj ⟨a, ha⟩
  exact ⟨τ.restrict (⨆ N, 𝒳.moduliField N) (⨆ N, 𝒳.moduliField N)
    fun a => ⟨key h, fun ha => τ.symm_apply_apply a ▸ key h.symm ha⟩, fun _ => rfl⟩

theorem isGalois {X : IntermediateField Qbar 𝒳.F} (h : 𝒳.levelField N ≤ X) : IsGalois X 𝒳.F := by
  let _ := 𝒳.val.toAlgebra
  have := Algebra.charZero_of_charZero Qbar 𝒳.F
  let φ : 𝒳.moduliField N →+* 𝒳.F := (IntermediateField.inclusion (le_iSup 𝒳.moduliField N)).toRingHom
  have := 𝒳.isAlgClosure N hg (φ.codRestrict X fun a => h a.2) fun _ => rfl
  obtain ⟨S, le, hS⟩ := 𝒳.exists_finset_induces N hg hP
  let j := IsScalarTower.toAlgHom X 𝒳.F 𝒳.K
  have : Normal X j.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 <| by
    rintro τ _ ⟨_, ⟨f, rfl⟩, rfl⟩
    obtain ⟨α, hα, -⟩ := hS τ.toRingEquiv fun f hf => τ.commutes ⟨f, h (le hf)⟩
    obtain ⟨σ, hσ⟩ := 𝒳.exists_restriction hg hP hα
    exact ⟨σ f, (hσ f).symm⟩
  have := Normal.of_algEquiv j.equivFieldRange.symm
  exact {}

theorem exists_rigid_level : ∃ N : OpenNormalSubgroup P, ∀ α, 𝒳.curve.Induces 𝒳.curve α (.refl _) →
    (∀ γ, γ⁻¹ * α γ ∈ N) → ∃ δ : P, ∀ γ, α γ = δ * γ * δ⁻¹ := 𝒳.curve.exists_rigid_level hP hg

theorem exists_proP_level : ∃ N, ∀ X : IntermediateField Qbar 𝒳.F, 𝒳.levelField N ≤ X →
    ∀ f : 𝒳.F, ∃ n, (minpoly X f).natDegree = p ^ n := by
  refine (Burnside.exists_level hP).imp fun N hN X h => ?_
  have := 𝒳.isGalois N hg hP h
  refine FieldOfModuli.exists_natDegree_eq_pow fun σ f => ?_
  obtain ⟨τ, hτ⟩ : ∃ τ : 𝒳.K ≃ₐ[Qbar] 𝒳.K, Function.Semiconj 𝒳.val σ τ := by
    obtain ⟨τ, hτ⟩ := 𝒳.exists_extension hg σ.toRingEquiv
    refine ⟨.ofRingEquiv (f := τ) fun c => ?_, fun f => (hτ f).symm⟩
    exact (hτ (algebraMap Qbar _ c)).trans (congrArg 𝒳.val ((σ.restrictScalars Qbar).commutes c))
  obtain ⟨S, le, hS⟩ := 𝒳.exists_finset_induces N hg hP
  obtain ⟨α, hα, small⟩ := hS τ.toRingEquiv fun f hf => (hτ f).symm.trans (congrArg _ (σ.commutes ⟨f, h (le hf)⟩))
  have power (m : ℕ) : ∃ β, 𝒳.curve.Induces 𝒳.curve β (τ ^ m).toRingEquiv ∧ ∀ γ, β γ = α^[m] γ := by
    induction m with
    | zero => exact ⟨_, .refl _, fun _ => rfl⟩
    | succ m ih => exact ih.elim fun β h => ⟨_, hα.trans h.1, fun γ => h.2 (α γ)⟩
  obtain ⟨N', hf⟩ := 𝒳.exists_mem f
  refine (hN α small N').imp fun n hn => 𝒳.val.injective (((hτ.iterate_right _) f).trans ?_)
  obtain ⟨β, hβ, e⟩ := power (p ^ n)
  rw [← AlgEquiv.coe_pow]
  exact (𝒳.mem_moduliField N').1 hf _ (hβ.mapsTo fun γ => e γ ▸ hn γ)

end MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve
