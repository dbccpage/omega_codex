import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.SurfaceGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Components
open Filter Topology Function Rigidity
open HyperbolicCurveLGroup

theorem exists_closed_transversal {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Countable I] [Nonempty I] (U : I → Subgroup G) (hU : ∀ i, IsOpen (U i : Set G))
    (separated : ∀ x, (∀ i, x ∈ U i) → x = 1) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ T : Set G, IsClosed T ∧ ∀ x, ∃! t : T, t.1⁻¹ * x ∈ H := by
  classical
  obtain ⟨f, hf, injective⟩ : ∃ f : G → ℝ, Continuous f ∧ Injective f := by
    have (i : I) := Subgroup.quotient_finite_of_isOpen _ (hU i)
    have (i : I) := QuotientGroup.discreteTopology (hU i)
    have : Nonempty (Σ i, G ⧸ U i) := ⟨Classical.arbitrary I, (1 : G)⟩
    obtain ⟨s, hs⟩ := exists_surjective_nat (Σ i, G ⧸ U i)
    let b (c : Σ i, G ⧸ U i) (x : G ⧸ U c.1) : Bool := x = c.2
    refine ⟨(↑) ∘ cantorSetHomeomorphNatToBool.symm ∘ fun (x : G) n => b (s n) x,
      continuous_subtype_val.comp <| (map_continuous _).comp <| continuous_pi fun n =>
        (continuous_of_discreteTopology (f := b (s n))).comp QuotientGroup.continuous_mk,
      Subtype.val_injective.comp <| (Homeomorph.injective _).comp fun x y h => ?_⟩
    have h : ∀ c, b c x = b c y := hs.forall.2 (congrFun h)
    exact inv_mul_eq_one.1 <| separated _ fun i => QuotientGroup.eq.1 (by simpa [b] using h ⟨i, y⟩)
  refine ⟨⋂ h ∈ H, {t | f t ≤ f (t * h)},
    isClosed_biInter fun h _ => isClosed_le hf (by fun_prop), fun x => ?_⟩
  obtain ⟨h, hh, least⟩ := hH.isCompact.exists_isMinOn ⟨1, H.one_mem⟩ (f := fun h => f (x * h))
    (by fun_prop)
  refine ⟨⟨x * h, Set.mem_iInter₂.2 fun h' hh' => ?_⟩, by simpa using hh, fun t ht =>
    Subtype.ext (injective (le_antisymm ?_ ?_))⟩
  · simpa [mul_assoc] using least (H.mul_mem hh hh')
  · simpa [mul_assoc] using Set.mem_iInter₂.1 t.2 _ (H.mul_mem ht hh)
  · simpa using least (H.inv_mem ht)

variable {p g : ℕ} {P : ProfiniteGrp.{0}} {N : OpenNormalSubgroup P} {α β : Aut P}

variable (P) in
def trivialLevel : OpenNormalSubgroup P := ⟨⊤, Subgroup.normal_of_characteristic ⊤⟩

variable (N) in
def congruenceSubgroup : Subgroup (Aut P) where
  carrier := {α | ∀ γ, γ⁻¹ * α γ ∈ N}
  one_mem' := by simp
  mul_mem' {α β} hα hβ γ := by simpa [mul_assoc] using mul_mem (hβ γ) (hα (β γ))
  inv_mem' {α} hα γ := by simpa using inv_mem (hα (α⁻¹ γ))

theorem congruenceSubgroup_mono : Monotone (congruenceSubgroup (P := P)) := fun _ _ h _ hα γ => h (hα γ)

theorem mul_inv_mem_congruenceSubgroup :
    β * α⁻¹ ∈ congruenceSubgroup N ↔ ∀ γ, (α γ : P ⧸ N.toSubgroup) = β γ :=
  (EquivLike.surjective α).forall.trans <| forall_congr' fun γ => by
    rw [QuotientGroup.eq, Aut.mul_apply, Aut.inv_apply_self]; rfl

theorem tendsto_iff_mk {I : Type*} {l : Filter I} {f : I → Aut P} : Tendsto f l (𝓝 α) ↔
    ∀ γ (N : OpenNormalSubgroup P), ∀ᶠ i in l, (f i γ : P ⧸ N.toSubgroup) = α γ := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  refine forall_congr' fun γ => ⟨fun h N => h.eventually ((isLocallyConstant_mk N).eventually_eq _),
    fun h => tendsto_nhds.2 fun U hU hα => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const_mul (α γ))) (by simpa)
  filter_upwards [h N] with i hi
  simpa using hN (QuotientGroup.eq.1 hi.symm)

instance instT2SpaceAutCarrierToTopTotallyDisconnectedSpaceToProfinite : T2Space (Aut P) := DFunLike.coe_injective.isEmbedding_induced.t2Space

instance instTotallyDisconnectedSpaceAutCarrierToTopToProfinite : TotallyDisconnectedSpace (Aut P) :=
  ⟨DFunLike.coe_injective.isEmbedding_induced.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

variable (hP : IsProSurfaceGroup p g P)
include hP

variable (α N) in
theorem eventually_mk_eq : ∀ᶠ β in 𝓝 α, ∀ γ, (β γ : P ⧸ N.toSubgroup) = α γ := by
  obtain ⟨a, b, h⟩ := hP.exists_generators
  filter_upwards [((Set.finite_range a).union (Set.finite_range b)).eventually_all.2
    fun γ _ => tendsto_iff_mk.1 (tendsto_id (x := 𝓝 α)) γ N] with β hβ
  have lc (β : Aut P) : IsLocallyConstant ((QuotientGroup.mk' N.toSubgroup).comp β.hom.1) :=
    (isLocallyConstant_mk N).comp_continuous (map_continuous β)
  exact DFunLike.congr_fun (eq_of_eqOn_generators h (lc β) (lc α) hβ)

variable (α) in
theorem hasBasis_nhds : (𝓝 α).HasBasis (fun _ => True) fun N => {β | β * α⁻¹ ∈ congruenceSubgroup N} := by
  have : Nonempty (OpenNormalSubgroup P) := ⟨trivialLevel P⟩
  have h := hasBasis_iInf_principal (s := fun N => {β | β * α⁻¹ ∈ congruenceSubgroup N})
    (Monotone.directed_ge fun _ _ h _ hβ => congruenceSubgroup_mono h hβ)
  convert h
  exact le_antisymm (h.ge_iff.2 fun N _ => (eventually_mk_eq N α hP).mono fun β hβ =>
    mul_inv_mem_congruenceSubgroup.2 fun γ => (hβ γ).symm) <| (tendsto_iff_mk (f := id)).2 fun γ N =>
      h.eventually_iff.2 ⟨N, trivial, fun β hβ => (mul_inv_mem_congruenceSubgroup.1 hβ γ).symm⟩

theorem compactSpace_aut : CompactSpace (Aut P) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun l _ => ?_⟩
  have limit (N : OpenNormalSubgroup P) : ∃ f ∈ {f : P →* P ⧸ N.toSubgroup | IsLocallyConstant f},
      ∀ᶠ β : Aut P in l, ∀ γ, β γ = f γ :=
    (Ultrafilter.eventually_exists_mem_iff (hP.finite_hom _)).1 <| .of_forall fun β =>
      ⟨(QuotientGroup.mk' _).comp β.hom.1, (isLocallyConstant_mk N).comp_continuous (map_continuous β),
        fun _ => rfl⟩
  choose f lc hf using limit
  obtain ⟨φ, hφ⟩ := exists_hom_of_compatible f lc fun {N N'} h x y => by
    obtain ⟨β, hβ, hβ'⟩ := ((hf N).and (hf N')).exists
    rw [← hβ, ← hβ', QuotientGroup.eq, QuotientGroup.eq]
    exact @h _
  have onto : Surjective φ := by
    rw [← Set.range_eq_univ, ← (isCompact_range (map_continuous φ)).isClosed.closure_eq]
    refine (dense_of_forall_mk fun N x => ?_).closure_eq
    obtain ⟨β, hβ⟩ := (hf N).exists
    exact ⟨_, ⟨β⁻¹ x, rfl⟩, by rw [hφ, ← hβ, Aut.apply_inv_self]⟩
  exact ⟨.ofBijective φ ⟨hP.injective_of_surjective hP φ onto, onto⟩, trivial,
    (tendsto_iff_mk (f := id)).2 fun γ N => (hf N).mono fun β hβ => (hβ γ).trans (hφ N γ).symm⟩

theorem isTopologicalGroup_aut : IsTopologicalGroup (Aut P) := by
  have := compactSpace_aut hP
  have : ContinuousMul (Aut P) := ⟨continuous_iff_continuousAt.2 fun x => tendsto_iff_mk.2 fun γ N => by
    filter_upwards [continuousAt_fst.eventually (eventually_mk_eq N x.1 hP),
      ((isLocallyConstant_mk N).comp_continuous
        ((map_continuous x.1).comp (Aut.continuous_apply γ).snd')).eventually_eq x] with y h h'
    exact (h _).trans h'⟩
  refine { continuous_inv := continuous_of_isClosed_graph ?_ }
  simp only [Function.graph, inv_eq_iff_mul_eq_one]
  exact isClosed_eq continuous_mul continuous_const

variable (N) in
theorem isOpen_congruenceSubgroup : IsOpen (congruenceSubgroup N : Set (Aut P)) :=
  have := isTopologicalGroup_aut hP
  Subgroup.isOpen_of_mem_nhds _ ((hasBasis_nhds 1 hP).mem_of_mem (i := N) trivial)

theorem exists_closed_transversal_aut {H : Subgroup (Aut P)} (hH : IsClosed (H : Set (Aut P))) :
    ∃ T : Set (Aut P), IsClosed T ∧ ∀ α, ∃! t : T, t.1⁻¹ * α ∈ H :=
  have := compactSpace_aut hP
  have := isTopologicalGroup_aut hP
  have := hP.countable_openNormalSubgroup
  have : Nonempty (OpenNormalSubgroup P) := ⟨trivialLevel P⟩
  exists_closed_transversal congruenceSubgroup (isOpen_congruenceSubgroup · hP)
    (fun _ h => Aut.ext fun γ => eq_of_forall_mk_eq fun N => (QuotientGroup.eq.2 (h N γ)).symm) hH

end MainClauses.AnabelianReciprocity.Forms.Moduli.Components
