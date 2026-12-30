import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open MeasureTheory Filter Topology

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {K K' : IntermediateField Qbar F}
  {z z' z'' : Point F}

theorem eventually_nhds_one_iff {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra.IsIntegral k L]
    {Q : (L ≃ₐ[k] L) → Prop} : (∀ᶠ τ in 𝓝 1, Q τ) ↔ ∃ s : Finset L, ∀ τ : L ≃ₐ[k] L, (∀ c ∈ s, τ c = c) → Q τ := by
  classical
  refine ⟨fun h => ?_, fun ⟨s, h⟩ => (s.eventually_all.2 fun c _ =>
    (stabilizer_isOpen_of_isIntegral (K := k) c).mem_nhds (one_mem _)).mono h⟩
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff k L _).1 h
  obtain ⟨s, rfl⟩ : E.FG := IntermediateField.essFiniteType_iff.1 inferInstance
  exact ⟨s, fun τ hτ => hE fun c => (IntermediateField.forall_mem_adjoin_smul_eq_self_iff k τ).2 hτ c c.2⟩

theorem Point.Equivalent.symm {X₀ : Subfield F} {t : Set F} (h : Point.Equivalent X₀ K t z z') :
    Point.Equivalent X₀ K t z' z :=
  h.imp fun _ h τ hτ => (h τ hτ).imp fun _ h => ⟨h.1, h.2.symm⟩

theorem Point.Equivalent.mono {X₀ : Subfield F} {t : Set F} (h : Point.Equivalent X₀ K' t z z') (hK : K ≤ K') :
    Point.Equivalent X₀ K t z z' :=
  h.imp fun _ h τ hτ => (h τ hτ).imp fun _ h =>
    ⟨h.1, fun s hs f hf => h.2.1 s hs f (chart_mono hK hf), fun s hs f hf => h.2.2 s hs f (chart_mono hK hf)⟩

namespace Tower
variable (T : Tower p F)

structure IsStable (K : IntermediateField Qbar F) : Prop where
  le : T.X ≤ K
  map_mem : ∀ (σ : F ≃ₐ[T.X₀] F) (f : F), σ f ∈ K ↔ f ∈ K

theorem isStable_top : T.IsStable ⊤ := ⟨le_top, fun _ _ => Iff.rfl⟩

theorem apply_eq_of_mem_t (σ : F ≃ₐ[T.X₀] F) (s : F) (hs : s ∈ T.t) : σ.toRingEquiv s = s :=
  σ.commutes ⟨s, T.subset₀ hs⟩

private theorem isStable_adjoin {S : Set F} (hS : (T.X₀ : Set F) ⊆ S) (h : ∀ σ : F ≃ₐ[T.X₀] F, ∀ f ∈ S, σ f ∈ S) :
    T.IsStable (.adjoin Qbar S) := by
  have key (σ : F ≃ₐ[T.X₀] F) : (IntermediateField.adjoin Qbar S).toSubfield ≤
      (IntermediateField.adjoin Qbar S).toSubfield.comap σ.toRingEquiv.toRingHom := by
    refine IntermediateField.adjoin_le_subfield _ _ ?_ fun f hf => IntermediateField.subset_adjoin _ _ (h σ f hf)
    rintro _ ⟨c, rfl⟩
    change σ.toRingEquiv _ ∈ IntermediateField.adjoin Qbar S
    rw [apply_algebraMap]
    exact IntermediateField.algebraMap_mem _ _
  exact ⟨T.adjoin_eq.ge.trans (IntermediateField.adjoin.mono _ _ _ hS),
    fun σ f => ⟨fun hf => σ.symm_apply_apply f ▸ key σ.symm hf, (key σ ·)⟩⟩

theorem isStable_base : T.IsStable T.X :=
  T.adjoin_eq ▸ T.isStable_adjoin subset_rfl fun σ f hf => Set.mem_of_eq_of_mem (σ.commutes ⟨f, hf⟩) hf

theorem isStable_tower (hU : Siegel.Uniqueness p (Fin T.genus)) : T.IsStable T.tower := by
  obtain ⟨ρ₀, -, h⟩ := T.map_θ₀
  rw [T.tower_eq hU, ← T.adjoin_eq, ← IntermediateField.adjoin_union]
  refine T.isStable_adjoin Set.subset_union_left ?_
  rintro σ f (hf | ⟨y, rfl⟩)
  exacts [.inl (Set.mem_of_eq_of_mem (σ.commutes ⟨f, hf⟩) hf), .inr ⟨_, (h σ y).symm⟩]

theorem exists_finset_fixes {u : Set F} (hu : u.Finite) (hX : u ⊆ T.X) : ∃ s : Finset Qbar,
    ∀ σ : F ≃ₐ[T.X₀] F, (∀ c ∈ s, constants σ.toRingEquiv c = c) → ∀ f ∈ u, σ f = f := by
  have key (f) (hf : f ∈ IntermediateField.adjoin Qbar (T.X₀ : Set F)) :
      ∀ᶠ τ in 𝓝 1, ∀ σ : F ≃ₐ[T.X₀] F, constants σ.toRingEquiv = τ → σ f = f := by
    induction hf using IntermediateField.adjoin_induction with
    | mem f hf => exact .of_forall fun _ σ _ => σ.commutes ⟨f, hf⟩
    | algebraMap c =>
      exact eventually_nhds_one_iff.2 ⟨{c}, fun τ h σ e => (constants_eq_iff.1 e c).trans (by rw [h c (by simp)])⟩
    | add _ _ _ _ h h' => filter_upwards [h, h'] with τ h h' σ e using by rw [map_add, h σ e, h' σ e]
    | inv _ _ h => filter_upwards [h] with τ h σ e using by rw [map_inv₀, h σ e]
    | mul _ _ _ _ h h' => filter_upwards [h, h'] with τ h h' σ e using by rw [map_mul, h σ e, h' σ e]
  exact (eventually_nhds_one_iff.1 (hu.eventually_all.2 fun f hf => key f (T.adjoin_eq.ge (hX hf)))).imp
    fun _ h σ hσ f hf => h _ hσ f hf σ rfl

def toGalois : (F ≃ₐ[T.X₀] F) →* Qbar ≃ₐ[ℚ] Qbar :=
  .mk' (fun σ => constants σ.toRingEquiv) fun σ σ' => map_mul constants σ.toRingEquiv σ'.toRingEquiv

theorem toGalois_apply_eq_iff (σ : F ≃ₐ[T.X₀] F) (c : Qbar) :
    T.toGalois σ c = c ↔ σ (algebraMap Qbar F c) = algebraMap Qbar F c :=
  ((apply_algebraMap σ.toRingEquiv c).congr_left.trans (algebraMap Qbar F).injective.eq_iff).symm

theorem continuous_toGalois : Continuous T.toGalois := by
  classical
  refine continuous_of_tendsto_nhds_one _ fun U hU => ?_
  obtain ⟨s, hs⟩ := eventually_nhds_one_iff.1 hU
  exact eventually_nhds_one_iff.2 ⟨s.image (algebraMap Qbar F), fun σ h =>
    hs _ fun c hc => (T.toGalois_apply_eq_iff σ c).2 (h _ (Finset.mem_image_of_mem _ hc))⟩

theorem eventually_mem_range : ∀ᶠ τ in 𝓝 1, τ ∈ T.toGalois.range := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  let E := IntermediateField.fixedField T.toGalois.range
  obtain ⟨s, hs⟩ := T.fg₀
  let L := IntermediateField.adjoin ℚ (s : Set F)
  have le : T.X₀ ≤ L.toSubfield := hs.le.trans (Subfield.closure_le.2 (IntermediateField.subset_adjoin ℚ _))
  let j : E →+* L := ((algebraMap Qbar F).comp (algebraMap E Qbar)).codRestrict L fun c => by
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := T.X₀) (algebraMap Qbar F c)).2
      fun σ => (T.toGalois_apply_eq_iff σ c).1 (c.2 ⟨_, σ, rfl⟩)
    exact Set.mem_of_eq_of_mem ha.symm (le a.2)
  let _ := j.toAlgebra
  have : Algebra.EssFiniteType ℚ L := IntermediateField.essFiniteType_iff.2 ⟨s, rfl⟩
  have : Algebra.IsAlgebraic ℚ E := .of_injective E.val Subtype.val_injective
  have := Integral.finite_of_isAlgebraic ℚ E L
  exact (krullTopology_mem_nhds_one_iff ℚ Qbar _).2 ⟨E, this, (InfiniteGalois.fixingSubgroup_fixedField
    ⟨T.toGalois.range, (isCompact_range T.continuous_toGalois).isClosed⟩).le⟩

theorem eventually_sameCentre (z : Point F) :
    ∀ᶠ τ in 𝓝 1, ∀ σ, T.toGalois σ = τ → Point.SameCentre T.X T.t (z.map σ.toRingEquiv) z := by
  classical
  obtain ⟨s, hs⟩ := T.isLinearSystem.exists_inChart z
  obtain ⟨G, hG⟩ := chart_fg T.isLinearSystem hs.1 T.fg
  have sub : (G : Set F) ⊆ chart T.X T.t s := hG ▸ Algebra.subset_adjoin
  obtain ⟨S, hS⟩ := T.exists_finset_fixes G.finite_toSet fun _ h => (sub h).1
  refine eventually_nhds_one_iff.2 ⟨S ∪ G.image z, ?_⟩
  rintro _ h σ rfl
  have hs' := (Point.inChart_map (T.apply_eq_of_mem_t σ)).2 hs
  refine ⟨s, hs', hs, fun f hf => Point.value_eq_of_mem_adjoin (sub.trans hs'.chart_le) (sub.trans hs.chart_le)
    (fun g hg => ?_) (hG ▸ hf)⟩
  conv_lhs => rw [← hS σ (fun c hc => h c (by simp [hc])) g hg]
  exact (z.value_map_apply σ.toRingEquiv g).trans (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))

namespace IsStable
variable {T} (hK : T.IsStable K)
include hK

theorem isLinearSystem : IsLinearSystem K T.t := T.isLinearSystem.mono hK.le

theorem sameCentre_map (σ : F ≃ₐ[T.X₀] F) (h : Point.SameCentre K T.t z z') :
    Point.SameCentre K T.t (z.map σ.toRingEquiv) (z'.map σ.toRingEquiv) :=
  h.map T.isLinearSystem.finite (T.apply_eq_of_mem_t σ) (hK.map_mem σ)

omit hK in
private theorem map_inv (σ : F ≃ₐ[T.X₀] F) : (z.map σ.toRingEquiv).map σ⁻¹.toRingEquiv = z :=
  congr(z.map ($(inv_mul_cancel σ)).toRingEquiv)

def decomposition (z : Point F) : Subgroup (F ≃ₐ[T.X₀] F) where
  carrier := {σ | Point.SameCentre K T.t (z.map σ.toRingEquiv) z}
  one_mem' := Point.SameCentre.refl T.isLinearSystem z
  mul_mem' {σ _} h h' := (hK.sameCentre_map σ h').trans hK.isLinearSystem h
  inv_mem' {σ} h := by
    have := (hK.sameCentre_map σ⁻¹ h).symm
    rwa [map_inv] at this

theorem isFixedBy_iff {σ : F ≃ₐ[T.X₀] F} : z.IsFixedBy K T.t σ ↔ σ ∈ hK.decomposition z :=
  Point.isFixedBy_iff hK.isLinearSystem (T.apply_eq_of_mem_t σ) (hK.map_mem σ)

theorem inv_mul_mem {σ σ' : F ≃ₐ[T.X₀] F} (h : Point.SameCentre K T.t (z.map σ'.toRingEquiv) (z.map σ.toRingEquiv)) :
    σ⁻¹ * σ' ∈ hK.decomposition z := by
  have := hK.sameCentre_map σ⁻¹ h
  rwa [map_inv] at this

theorem decomposition_eq (h : Point.SameCentre K T.t z z') : hK.decomposition z = hK.decomposition z' :=
  have ht := hK.isLinearSystem
  Subgroup.ext fun σ => ⟨fun hσ => ((hK.sameCentre_map σ h.symm).trans ht hσ).trans ht h,
    fun hσ => ((hK.sameCentre_map σ h).trans ht hσ).trans ht h.symm⟩

theorem isClosed_decomposition (z : Point F) : IsClosed (hK.decomposition z : Set (F ≃ₐ[T.X₀] F)) := by
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  have : ContinuousSMul (F ≃ₐ[T.X₀] F) F := continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  refine isClosed_of_closure_subset fun σ hσ => hK.isFixedBy_iff.1 fun s hs f hf e => ?_
  exact closure_minimal (fun σ h => hK.isFixedBy_iff.2 h s hs f hf e)
    ((isClosed_discrete {g : F | z g = 0}).preimage (continuous_id.smul (continuous_const (y := f)))) hσ

theorem equivalent_iff : Point.Equivalent T.X₀ K T.t z z' ↔
    ∀ᶠ τ in 𝓝 1, τ ∈ (hK.decomposition z ⊓ hK.decomposition z').map T.toGalois := by
  simp only [eventually_nhds_one_iff, Point.Equivalent, hK.isFixedBy_iff]
  exact exists_congr fun s => ⟨fun h τ hτ => (h τ.toRingEquiv hτ).imp fun σ h => ⟨h.2, constants_eq_iff.2 h.1⟩,
    fun h τ hτ => (h τ.toRatAlgEquiv hτ).imp fun σ h => ⟨constants_eq_iff.1 h.2, h.1⟩⟩

end IsStable

theorem exists_decomposition (z : Point F) : ∃ s : Finset Qbar, ∀ τ : Qbar ≃ₐ[ℚ] Qbar, (∀ c ∈ s, τ c = c) →
    ∃ σ : F ≃ₐ[T.X₀] F, constants σ.toRingEquiv = τ ∧ Point.SameCentre ⊤ T.t (z.map σ.toRingEquiv) z := by
  refine eventually_nhds_one_iff.1 ?_
  filter_upwards [T.eventually_mem_range, T.eventually_sameCentre z] with τ ⟨σ, e⟩ h
  obtain ⟨γ, hγ⟩ := (h σ e).exists_map T.isLinearSystem
  let γ₀ : F ≃ₐ[T.X₀] F := .ofRingEquiv (f := γ.toRingEquiv) fun f =>
    γ.commutes ⟨f, T.adjoin_eq.le (IntermediateField.subset_adjoin _ _ f.2)⟩
  refine ⟨γ₀ * σ, (map_mul constants γ.toRingEquiv σ.toRingEquiv).trans ?_, hγ⟩
  rw [constants_algEquiv, one_mul]
  exact e

theorem equivalent_of_sameCentre (hK : T.IsStable K) (h : Point.SameCentre K T.t z z') :
    Point.Equivalent T.X₀ K T.t z z' := by
  rw [hK.equivalent_iff, hK.decomposition_eq h, inf_idem]
  filter_upwards [eventually_nhds_one_iff.2 (T.exists_decomposition z')] with τ ⟨σ, e, h⟩
  exact ⟨σ, h.mono le_top, e⟩

theorem equivalent_congr (hK : T.IsStable K) (h : Point.SameCentre K T.t z' z'') :
    Point.Equivalent T.X₀ K T.t z z' ↔ Point.Equivalent T.X₀ K T.t z z'' := by
  rw [hK.equivalent_iff, hK.equivalent_iff, hK.decomposition_eq h]

theorem equivalence (hU : Siegel.Uniqueness p (Fin T.genus)) :
    Equivalence (Point.Equivalent T.X₀ T.tower T.t) := by
  have hK := T.isStable_tower hU
  refine ⟨fun z => T.equivalent_of_sameCentre hK (.refl T.isLinearSystem z), .symm, fun {x y z} h h' => ?_⟩
  rw [hK.equivalent_iff] at *
  filter_upwards [h, h'] with τ ⟨σ, ⟨a, b⟩, e⟩ ⟨σ', ⟨a', b'⟩, e'⟩
  have one : constants (σ'⁻¹ * σ).toRingEquiv = 1 := show T.toGalois _ = 1 by simp [e, e']
  let γ : F ≃ₐ[T.X] F := .ofRingEquiv (f := (σ'⁻¹ * σ).toRingEquiv) fun f => by
    obtain ⟨s, hs⟩ := T.exists_finset_fixes (Set.finite_singleton f.1) (by simp)
    exact hs (σ'⁻¹ * σ) (fun c _ => congr($one c)) f rfl
  have triv := T.rho_eq_one hU (σ := γ) (z := y) (hK.isFixedBy_iff.2 (mul_mem (inv_mem a') b))
  have : σ'⁻¹ * σ ∈ hK.decomposition z := hK.isFixedBy_iff.1 fun s _ f hf e =>
    (congrArg z (T.mem_tower_iff_fixed.1 hf.1 γ triv)).trans e
  exact ⟨σ, ⟨a, by simpa using (hK.decomposition z).mul_mem b' this⟩, e⟩

private theorem eventually_mem_map_inf {H N : Subgroup (F ≃ₐ[T.X₀] F)} (hH : IsClosed (H : Set (F ≃ₐ[T.X₀] F)))
    (hN : IsOpen (N : Set (F ≃ₐ[T.X₀] F))) (h : ∀ᶠ τ in 𝓝 1, τ ∈ H.map T.toGalois) :
    ∀ᶠ τ in 𝓝 1, τ ∈ (N ⊓ H).map T.toGalois := by
  have := N.quotient_finite_of_isOpen hN
  have := N.finiteIndex_of_finite_quotient
  have := (H.map T.toGalois).quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ h)
  have : ((N ⊓ H).map T.toGalois).FiniteIndex := ⟨by
    rw [← Subgroup.subgroupOf_map_subtype, Subgroup.map_map, Subgroup.index_map, MonoidHom.range_comp,
      Subgroup.range_subtype]
    exact mul_ne_zero (Subgroup.finiteIndex_of_le le_sup_left).1 Subgroup.index_ne_zero_of_finite⟩
  exact (((N ⊓ H).map T.toGalois).isOpen_of_isClosed_of_finiteIndex
    (T.continuous_toGalois.isClosedMap _ ((N.isClosed_of_isOpen hN).inter hH))).mem_nhds (one_mem _)

theorem sameRepresentation (hU : Siegel.Uniqueness p (Fin T.genus))
    (h : Point.Equivalent T.X₀ T.tower T.t z z') : T.SameRepresentation z z' := by
  have hK := T.isStable_tower hU
  obtain ⟨ρ₀, cont, hρ⟩ := T.map_θ₀
  obtain ⟨s, hs⟩ := T.isLinearSystem.exists_inChart z
  obtain ⟨s', hs'⟩ := T.isLinearSystem.exists_inChart z'
  have act {z : Point F} {s σ} (hs : z.InChart T.t s) (h : σ ∈ hK.decomposition z) (y) :
      T.toGalois σ (z (T.θ y / s)) = z (T.θ (Siegel.act (ρ₀ σ) y) / s) := by
    rw [(Point.SameCentre.symm h).value_eq hK.isLinearSystem (f := T.θ (Siegel.act (ρ₀ σ) y) / s) (hs.mem_stalk
      ⟨T.tower.div_mem (T.θ_mem_tower _) (hK.isLinearSystem.subset hs.1), (T.θ_mem s hs.1 _).2⟩), ← hρ]
    refine (z.value_map_apply σ.toRingEquiv _).symm.trans ?_
    rw [map_div₀, T.apply_eq_of_mem_t σ s hs.1]
    rfl
  have small : ∀ᶠ σ in 𝓝 1, ∀ i j, (p : ℤ_[p]) ^ 2 ∣ (ρ₀ σ - 1) i j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have : Tendsto (fun σ => ‖(ρ₀ σ - 1) i j‖) (𝓝 1) (𝓝 0) :=
      ((cont.sub continuous_const).matrix_elem i j).norm.tendsto' 1 0 (by simp)
    filter_upwards [this.eventually_le_const (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-(2 : ℕ)))] with σ h
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ 2).1 h)
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 small
  have closed := (hK.isClosed_decomposition z).inter (hK.isClosed_decomposition z')
  obtain ⟨σ, hσ⟩ := Eventually.choice (T.eventually_mem_map_inf (H := hK.decomposition z ⊓ hK.decomposition z') closed
    E.fixingSubgroup_isOpen (hK.equivalent_iff.1 h))
  have lim : Tendsto (fun τ => ρ₀ (σ τ)) (𝓝 1) (𝓝 1) := by
    refine tendsto_nhds.2 fun U hU' one => ?_
    have bad := T.continuous_toGalois.isClosedMap _ ((E.fixingSubgroup_isClosed.inter closed).sdiff (hU'.preimage cont))
    have := bad.compl_mem_nhds (x := 1) fun ⟨γ, ⟨⟨a, b, _⟩, c⟩, e⟩ => c <| Set.mem_of_eq_of_mem (x := ρ₀ γ)
      (T.eq_one_of_fixes hU hs (hE a) fun y => by rw [← act hs b, e]; rfl) one
    filter_upwards [this, hσ] with τ a b using of_not_not fun c => a ⟨σ τ, ⟨b.1, c⟩, b.2⟩
  exact ⟨s, s', _, hs, hs', ⟨lim, hσ.mono fun τ h y => by rw [← act hs h.1.2.1, h.2]⟩,
    ⟨lim, hσ.mono fun τ h y => by rw [← act hs' h.1.2.2, h.2]⟩⟩

theorem ae_not (hK : T.IsStable K) (h : ¬ Point.Equivalent T.X₀ K T.t z z')
    (R : Place → Point F → Point F → Prop) {u : Set F} (hu : u.Finite) (hX : u ⊆ T.X)
    (hR : ∀ σ : F ≃ₐ[T.X₀] F, (∀ f ∈ u, σ f = f) → ∀ w : Place,
      R (w.comp (constants σ.toRingEquiv)) z z' → R w (z.map σ.toRingEquiv) (z'.map σ.toRingEquiv))
    (hc : ∀ w, ∃ E : Set (Point F), E.Countable ∧ ∀ x x', Point.SameCentre T.X T.t z x →
      Point.SameCentre ⊤ T.t z' x' → R w x x' → ∃ x₁ ∈ E, Point.SameCentre K T.t x x₁) :
    ∀ᵐ w : Place, ¬ R w z z' := by
  choose E countable hE using hc
  let H := (hK.decomposition z ⊓ hK.decomposition z').map T.toGalois
  have null (w₀ : Place) (x : Point F) : ∀ᵐ w : Place, ∀ σ ∈ hK.decomposition z',
      Point.SameCentre K T.t (z.map σ.toRingEquiv) x → w₀.comp (T.toGalois σ) ≠ w := by
    by_cases! ex : ∀ σ ∈ hK.decomposition z', ¬ Point.SameCentre K T.t (z.map σ.toRingEquiv) x
    · exact .of_forall fun _ σ a b => (ex σ a b).elim
    obtain ⟨σ₀, a₀, b₀⟩ := ex
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((w₀.comp (T.toGalois σ₀)).volume_orbit (H := H)
      (T.continuous_toGalois.isClosedMap _ ((hK.isClosed_decomposition z).inter (hK.isClosed_decomposition z')))
      fun ho => h (hK.equivalent_iff.2 (ho.mem_nhds H.one_mem)))]
    rintro _ hw σ a b rfl
    refine hw ⟨_, ⟨σ₀⁻¹ * σ, ⟨hK.inv_mul_mem (b.trans hK.isLinearSystem b₀.symm),
      Subgroup.mul_mem _ (Subgroup.inv_mem _ a₀) a⟩, rfl⟩, ?_⟩
    exact Prod.ext rfl (show w₀.2 * _ * _ = w₀.2 * _ by simp [mul_assoc])
  obtain ⟨s, hs⟩ := T.exists_finset_fixes hu hX
  have nhd := ((eventually_nhds_one_iff.2 (T.exists_decomposition z')).and (T.eventually_sameCentre z)).and
    (eventually_nhds_one_iff.2 ⟨s, fun _ => id⟩)
  obtain ⟨I, hI⟩ := compact_covered_by_mul_left_translates isCompact_univ ⟨1, mem_interior_iff_mem_nhds.2 nhd⟩
  have : Countable Nat.Primes := inferInstanceAs (Countable {p : ℕ // p.Prime})
  filter_upwards [ae_all_iff.2 fun v : Option Nat.Primes => I.eventually_all.2 fun τ _ =>
    (ae_ball_iff (countable (v, τ⁻¹))).2 fun x _ => null (v, τ⁻¹) x] with w hw r
  obtain ⟨τ, hτ, ⟨⟨σ, e, a⟩, b⟩, c⟩ := Set.mem_iUnion₂.1 (hI (Set.mem_univ w.2))
  have eq : Place.comp (w.1, τ⁻¹) (constants σ.toRingEquiv) = w :=
    Prod.ext rfl (show τ⁻¹ * _ = w.2 by rw [e]; exact inv_mul_cancel_left _ _)
  obtain ⟨x, hx, same⟩ := hE (w.1, τ⁻¹) _ _ (b σ e).symm a.symm (hR σ (hs σ (e ▸ c)) _ (eq.symm ▸ r))
  exact hw w.1 τ hτ x hx σ (a.mono le_top) same eq

end Tower
end MainClauses.AnabelianReciprocity.Forms.Transfer
