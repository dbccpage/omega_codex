import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Groups
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.ModelCover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps.PuncturedModel
open Topology IntermediateField AnabelianReciprocityLaw.Layers.Places Descent Descent.Models
open AnabelianReciprocityLaw (Extension)
open Forms.Rigidity (Place IsProPGroup smul_valuationSubring_eq_iff)
open scoped Pointwise

variable {p : ℕ} {K k : Type} [Field K] [Field k] [Algebra K k] {X : Extension K} (M : PuncturedModel p X k)

theorem kernel_le_ker : M.C.kernel ≤ M.f.ker := fun s hs =>
  (M.eq_one_iff ⟨s, M.C.kernel_le_geometric hs⟩).2 fun _ h _ => h hs

theorem inertiaGroup_le_ker {V : ValuationSubring M.C.Ω} (hV : V ∈ M.C.places)
    (hc : V.comap (algebraMap M.C.F M.C.Ω) ∉ M.C.cusps) : M.C.inertiaGroup V ≤ M.f.ker := fun _ hs =>
  M.kernel_le_ker (subset_closure (Subgroup.subset_closure ⟨V, hV, hc, hs⟩))

theorem mem_cuspGroups {I : Subgroup X.E} : I ∈ X.cuspGroups ↔ ∃ V ∈ M.C.places,
    V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps ∧ I = (M.C.inertiaGroup V).map M.f := by
  simp only [M.cuspGroups, SetLike.ext'_iff (p := I)]
  rfl

theorem mem_cusps_iff (hX : ⊥ ∉ X.cuspGroups) {V : ValuationSubring M.C.Ω} (hV : V ∈ M.C.places) :
    V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps ↔ (M.C.inertiaGroup V).map M.f ≠ ⊥ :=
  ⟨fun hc e => hX (M.mem_cuspGroups.2 ⟨V, hV, hc, e.symm⟩),
    not_imp_comm.1 fun hc => (Subgroup.map_eq_bot_iff _).2 (M.inertiaGroup_le_ker hV hc)⟩

theorem isClosed_geometric_inf_ker : IsClosed (SetLike.coe (M.C.geometric ⊓ M.f.ker)) :=
  M.C.isClosed_geometric.inter (isClosed_singleton.preimage M.continuous)

def geometricHom : M.C.geometric →* X.Δ :=
  (M.f.comp M.C.geometric.subtype).codRestrict _ fun s => M.map.le ⟨s, s.2, rfl⟩

theorem geometricHom_surjective : Function.Surjective M.geometricHom := fun δ =>
  let ⟨s, hs, h⟩ := M.map.ge δ.2
  ⟨⟨s, hs⟩, Subtype.ext h⟩

structure IsCover (E : Type) [Field E] [MulSemiringAction X.Δ E] [Algebra E M.C.Ω] : Prop where
  isAlgebraic : Algebra.IsAlgebraic E M.C.Ω
  mem_range : ∀ x, (∀ s ∈ M.C.geometric, M.f s = 1 → s x = x) → x ∈ Set.range (algebraMap E M.C.Ω)
  map_smul : ∀ (s : M.C.geometric) (y : E),
    algebraMap E M.C.Ω (M.geometricHom s • y) = s.1 (algebraMap E M.C.Ω y)

namespace IsCover
variable {M} {E : Type} [Field E] [MulSemiringAction X.Δ E] [Algebra E M.C.Ω] (h : M.IsCover E)
include h

theorem apply_smul {ε : E → E} {s : Gal(M.C.Ω/M.C.F)}
    (hs : ∀ y, algebraMap E M.C.Ω (ε y) = s (algebraMap E M.C.Ω y)) (γ : X.Δ) (y : E) :
    ε (γ • y) = MulAut.conjNormal (M.f s) γ • ε y := by
  obtain ⟨t, rfl⟩ := M.geometricHom_surjective γ
  have e : MulAut.conjNormal (M.f s) (M.geometricHom t) = M.geometricHom (MulAut.conjNormal s t) :=
    Subtype.ext (by simp [geometricHom])
  apply (algebraMap E M.C.Ω).injective
  simp [e, hs, h.map_smul]

theorem apply_eq {s : Gal(M.C.Ω/M.C.F)} (hs : s ∈ M.C.geometric ⊓ M.f.ker) (y : E) :
    s (algebraMap E M.C.Ω y) = algebraMap E M.C.Ω y := by
  have e : M.geometricHom ⟨s, hs.1⟩ = 1 := Subtype.ext hs.2
  exact (h.map_smul ⟨s, hs.1⟩ y).symm.trans (by rw [e, one_smul])

theorem exists_restrict : ∃ ρ : Gal(M.C.Ω/M.C.F) →* E ≃+* E,
    ∀ s y, algebraMap E M.C.Ω (ρ s y) = s (algebraMap E M.C.Ω y) := by
  have (s : Gal(M.C.Ω/M.C.F)) : ∃ ψ : E →+* E, ∀ y, algebraMap E M.C.Ω (ψ y) = s (algebraMap E M.C.Ω y) :=
    exists_comp_eq (s.toRingHom.comp (algebraMap E M.C.Ω)) fun y => h.mem_range _ fun t ht hf =>
      s.symm_apply_eq.1 (h.apply_eq ((M.C.geometric.normal_inf_normal M.f.ker).conj_mem' t ⟨ht, hf⟩ s) y)
  choose ψ hψ using this
  refine ⟨.mk' (fun s => .ofRingHom (ψ s) (ψ s⁻¹) ?_ ?_) fun s t => ?_, hψ⟩ <;> ext y <;>
    exact (algebraMap E M.C.Ω).injective (by simp [hψ])

theorem forall_smul_eq_iff {y : E} : (∀ γ : X.Δ, γ • y = y) ↔
    ∀ s ∈ M.C.geometric, s (algebraMap E M.C.Ω y) = algebraMap E M.C.Ω y := by
  rw [M.geometricHom_surjective.forall, Subtype.forall]
  simp only [← (algebraMap E M.C.Ω).injective.eq_iff, h.map_smul]

variable [CharZero k]

theorem isOpen (y : E) : IsOpen (MulAction.stabilizer X.Δ y : Set X.Δ) := by
  have := compactSpace_geometric M.C
  have hc : Continuous M.geometricHom := (M.continuous.comp continuous_subtype_val).subtype_mk _
  rw [← (hc.isClosedMap.isQuotientMap hc M.geometricHom_surjective).isOpen_preimage]
  convert (stabilizer_isOpen_of_isIntegral (K := M.C.F) (algebraMap E M.C.Ω y)).preimage
    (continuous_subtype_val (p := (· ∈ M.C.geometric))) using 1
  exact Set.ext fun s => (algebraMap E M.C.Ω).injective.eq_iff.symm.trans (h.map_smul s y).congr_left

theorem faithfulSMul : FaithfulSMul X.Δ E := by
  refine faithfulSMul_iff.2 <| M.geometricHom_surjective.forall.2 fun s hs => Subtype.ext <|
    And.right <| (InfiniteGalois.fixingSubgroup_fixedField ⟨_, M.isClosed_geometric_inf_ker⟩).le (x := s.1) ?_
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := h.mem_range x fun t ht hf => hx ⟨t, ht, hf⟩
  exact (h.map_smul s y).symm.trans (congrArg _ (hs y))

theorem map_stabilizer {V : ValuationSubring M.C.Ω} (hV : V ∈ M.C.places) :
    (MulAction.stabilizer X.Δ (V.comap (algebraMap E M.C.Ω))).map X.Δ.subtype = (M.C.inertiaGroup V).map M.f := by
  have comap (s) : M.geometricHom s • V.comap (algebraMap E M.C.Ω) = (s.1 • V).comap (algebraMap E M.C.Ω) :=
    smul_valuationSubring_eq_iff.2 fun y => by simp [h.map_smul, mem_smul_iff]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨s, rfl⟩ := M.geometricHom_surjective γ
    obtain ⟨t, ⟨ht, hf⟩, e⟩ := exists_mem_smul_eq (V := s.1 • V) (W := V) M.isClosed_geometric_inf_ker
      fun x hx => by
        obtain ⟨y, rfl⟩ := h.mem_range x fun t ht hf => hx ⟨t, ht, hf⟩
        exact SetLike.ext_iff.1 ((comap s).symm.trans hγ) y
    exact ⟨t * s, mem_inertia hV (mul_mem ht s.2) ((mul_smul _ _ _).trans e),
      (map_mul _ _ _).trans (mul_eq_right.2 hf)⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨M.geometricHom ⟨s, M.C.inertia_subset_geometric hV hs⟩,
      (comap _).trans (by rw [M.C.smul_eq_of_mem_inertia hs]), rfl⟩

theorem mem_cusps_iff (hX : ⊥ ∉ X.cuspGroups) {V : ValuationSubring M.C.Ω} (hV : V ∈ M.C.places) :
    V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps ↔
      MulAction.stabilizer X.Δ (V.comap (algebraMap E M.C.Ω)) ≠ ⊥ := by
  rw [M.mem_cusps_iff hX hV, ← h.map_stabilizer hV, Ne, Subgroup.map_eq_bot_iff_of_injective _ X.Δ.subtype_injective]

variable {κ : Type} [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Algebra κ E] {j : κ →ₐ[k] M.C.Ω}
  (hj : ∀ c, algebraMap E M.C.Ω (algebraMap κ E c) = j c)
include hj

theorem fg [SMulCommClass X.Δ κ E] : (FixedPoints.intermediateField X.Δ : IntermediateField κ E).FG := by
  obtain ⟨S, hS⟩ := M.C.fg
  have hF (x) (hx : x ∈ S) (s : Gal(M.C.Ω/M.C.F)) : s x = x :=
    s.commutes ⟨x, hS.le (subset_adjoin _ _ hx)⟩
  refine fg_def.2 ⟨_, S.finite_toSet.preimage (algebraMap E M.C.Ω).injective.injOn, le_antisymm
    (adjoin_le_iff.2 fun y hy => h.forall_smul_eq_iff.2 fun s _ => hF _ hy s) fun y hy => ?_⟩
  let L := (adjoin κ (algebraMap E M.C.Ω ⁻¹' S)).toSubfield.map (algebraMap E M.C.Ω)
  have hκ (x) (hx : IsAlgebraic k x) : x ∈ L := by
    obtain ⟨c, rfl⟩ := (isAlgebraic_iff j).1 hx
    exact ⟨_, IntermediateField.algebraMap_mem _ c, hj c⟩
  have hL : (adjoin k (S : Set M.C.Ω)).toSubfield ≤ L := by
    refine Subfield.closure_le.2 ?_
    rintro x (⟨c, rfl⟩ | hx)
    · exact hκ _ (isAlgebraic_algebraMap c)
    · obtain ⟨z, rfl⟩ := h.mem_range x fun s _ _ => hF x hx s
      exact ⟨z, subset_adjoin _ _ hx, rfl⟩
  obtain ⟨z, hz, e⟩ := mem_of_forall_apply_eq L (fun a : M.C.F => hL (hS.ge a.2)) fun s hs =>
    h.forall_smul_eq_iff.1 hy s ((M.C.mem_geometric s).2 fun x hx => hs x (hκ x hx))
  exact (algebraMap E M.C.Ω).injective e ▸ hz

def place {V : ValuationSubring M.C.Ω} (hV : V ∈ M.C.places) : Place κ E :=
  haveI := h.isAlgebraic
  ⟨V.comap (algebraMap E M.C.Ω), comap_ne_top hV.1, fun c => hV.2 _ ((isAlgebraic_iff j).2 ⟨c, (hj c).symm⟩)⟩

omit [CharZero k] in
theorem exists_place_eq (w : Place κ E) : ∃ (V : _) (hV : V ∈ M.C.places), h.place hj hV = w := by
  obtain ⟨W, hW, hκ⟩ := w
  obtain ⟨V, rfl⟩ := exists_comap_eq (algebraMap E M.C.Ω) W
  exact ⟨V, ⟨fun e => hW (top_unique fun _ _ => e.ge trivial), fun x hx =>
    let ⟨c, hc⟩ := (isAlgebraic_iff j).1 hx; (hj c).trans hc ▸ hκ c⟩, rfl⟩

theorem mem_cuspGroups (hX : ⊥ ∉ X.cuspGroups) (I : Subgroup X.E) :
    I ∈ X.cuspGroups ↔ I ≠ ⊥ ∧ ∃ w : Place κ E, (MulAction.stabilizer X.Δ w.ring).map X.Δ.subtype = I := by
  refine M.mem_cuspGroups.trans ⟨?_, fun ⟨ne, w, e⟩ => ?_⟩
  · rintro ⟨V, hV, hc, rfl⟩
    exact ⟨(M.mem_cusps_iff hX hV).1 hc, h.place hj hV, h.map_stabilizer hV⟩
  · obtain ⟨V, hV, rfl⟩ := h.exists_place_eq hj w
    obtain rfl := e.symm.trans (h.map_stabilizer hV)
    exact ⟨V, hV, (M.mem_cusps_iff hX hV).2 ne, rfl⟩

theorem exists_root [NeZero p] (hΔ : IsProPGroup p X.Δ) (f : E)
    (hf : ∀ w : Place κ E, MulAction.stabilizer X.Δ w.ring = ⊥ →
      ∃ u, w.ring.valuation f = w.ring.valuation u ^ p) : ∃ u, f = u ^ p := by
  have := compactSpace_geometric M.C
  have := compactSpace_Δ X
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E M.C.Ω f) (NeZero.pos p)
  have ho := stabilizer_isOpen_of_isIntegral (K := M.C.F) r
  have hker : M.C.kernel ≤ MulAction.stabilizer _ r := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun s ⟨V, hV, hc, hs⟩ => ?_)
      (Subgroup.isClosed_of_isOpen _ ho)
    have le := M.inertiaGroup_le_ker hV hc
    have fix := h.apply_eq ⟨M.C.inertia_subset_geometric hV hs, le hs⟩
    obtain ⟨u, hu⟩ := hf (h.place hj hV) <| (Subgroup.map_eq_bot_iff_of_injective _ X.Δ.subtype_injective).1 <|
      (h.map_stabilizer hV).trans ((Subgroup.map_eq_bot_iff _).2 le)
    have e : (h.place hj hV).ring.valuation.IsEquiv (V.valuation.comap (algebraMap E _)) :=
      Valuation.isEquiv_iff_val_lt_one.2 (valuation_comap_lt_one_iff V _ _)
    rw [← map_pow, e.eq_iff, Valuation.comap_apply, ← hr, map_pow, map_pow,
      pow_left_inj₀ zero_le zero_le (NeZero.ne p)] at hu
    exact inertia_apply_root (n := p) hV hs (hr ▸ fix f) (fix u) hu
  let H := (MulAction.stabilizer _ r).subgroupOf M.C.geometric
  have hH : IsOpen (H : Set M.C.geometric) := ho.preimage continuous_subtype_val
  have := H.quotient_finite_of_isOpen hH
  have := H.finiteIndex_of_finite_quotient
  let N : OpenNormalSubgroup M.C.geometric := ⟨⟨H.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H.normalCore_isClosed (H.isClosed_of_isOpen hH))⟩, H.normalCore_normal⟩
  have hN : IsPGroup p (M.C.geometric ⧸ H.normalCore) := (isPGroup_quotient_iff _).2 fun s => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (h.isOpen f) (one_mem _)
    obtain ⟨n, hn⟩ := (isPGroup_quotient_iff _).1 (hΔ U) (M.geometricHom s)
    refine ⟨n + 1, fun t => ?_⟩
    rw [pow_succ, pow_mul, ← conj_pow]
    refine pow_apply_root (n := p) (t * s ^ p ^ n * t⁻¹).2 ?_
    rw [hr, ← h.map_smul, map_mul, map_mul, map_pow, map_inv]
    exact congrArg _ (hU (U.isNormal'.conj_mem _ hn _))
  obtain ⟨u, rfl⟩ := h.mem_range r fun s hs hf => H.normalCore_le <|
    (M.eq_one_iff ⟨s, hs⟩).1 hf N (Subgroup.normal_le_normalCore.2 fun _ ht => hker ht) hN
  exact ⟨u, (algebraMap E M.C.Ω).injective (by rw [map_pow, hr])⟩

end IsCover

theorem IsCover.exists_isSymmetry {M : PuncturedModel p X k} {κ : Type} [Field κ] {Y : PuncturedCover p X κ}
    [Algebra Y.E M.C.Ω] (h : M.IsCover Y.E) {j : κ → M.C.Ω}
    (hj : ∀ c, algebraMap Y.E M.C.Ω (algebraMap κ Y.E c) = j c) {s : Gal(M.C.Ω/M.C.F)} {σ : κ ≃+* κ}
    (hs : ∀ c, s (j c) = j (σ c)) :
    ∃ ε, Y.IsSymmetry σ (M.f s) ε ∧ ∀ y, algebraMap Y.E M.C.Ω (ε y) = s (algebraMap Y.E M.C.Ω y) :=
  let ⟨ρ, hρ⟩ := h.exists_restrict
  ⟨ρ s, ⟨fun c => (algebraMap Y.E M.C.Ω).injective (by rw [hρ, hj, hj, hs]), h.apply_smul (hρ s)⟩, hρ s⟩

variable [CharZero k]

theorem exists_isCover : ∃ (E : Type) (_ : Field E) (_ : MulSemiringAction X.Δ E) (_ : Algebra E M.C.Ω),
    M.IsCover E := by
  let E := fixedField (M.C.geometric ⊓ M.f.ker)
  let r : M.C.geometric →* Gal(E/M.C.F) := (AlgEquiv.restrictNormalHom E).comp M.C.geometric.subtype
  have hr (s) (y : E) : (r s y).1 = s.1 y := AlgEquiv.restrictNormalHom_apply E s.1 y
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X.Δ →* Gal(E/M.C.F), ∀ s, ρ (M.geometricHom s) = r s :=
    ⟨M.geometricHom.liftOfSurjective M.geometricHom_surjective ⟨r, fun s hs => AlgEquiv.ext fun y =>
      Subtype.ext ((hr s y).trans (y.2 ⟨s, s.2, congrArg Subtype.val hs⟩))⟩,
      fun s => MonoidHom.liftOfRightInverse_comp_apply ..⟩
  let a := MulSemiringAction.compHom E ρ
  exact ⟨E, inferInstance, a, inferInstance, inferInstance,
    fun x hx => ⟨⟨x, fun s => hx s s.2.1 s.2.2⟩, rfl⟩,
    fun s y => (congrArg Subtype.val (AlgEquiv.congr_fun (hρ s) y)).trans (hr s y)⟩

theorem exists_cover [Fact p.Prime] (hX : IsProHyperbolic p X) {κ : Type} [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] (j : κ →ₐ[k] M.C.Ω) :
    ∃ (Y : PuncturedCover p X κ) (_ : Algebra Y.E M.C.Ω), M.IsCover Y.E ∧
      ∀ c, algebraMap Y.E M.C.Ω (algebraMap κ Y.E c) = j c := by
  obtain ⟨E, _, _, _, h⟩ := M.exists_isCover
  have hκ (c s) (hs : s ∈ M.C.geometric) : s (j c) = j c :=
    (M.C.mem_geometric s).1 hs _ ((isAlgebraic_iff j).2 ⟨c, rfl⟩)
  obtain ⟨ψ, hψ⟩ := exists_comp_eq (F := E) j.toRingHom fun c => h.mem_range _ fun s hs _ => hκ c s hs
  let _ := ψ.toAlgebra
  have hj (c) : algebraMap E M.C.Ω (algebraMap κ E c) = j c := hψ c
  have : SMulCommClass X.Δ κ E := ⟨fun γ c y => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul',
      (h.forall_smul_eq_iff (y := algebraMap κ E c)).2 (hj c ▸ hκ c)]⟩
  have htr : Algebra.trdeg κ E = 1 := by
    let _ := j.toAlgebra
    have := IsScalarTower.of_algHom j
    have : IsScalarTower κ E M.C.Ω := .of_algebraMap_eq fun c => (hj c).symm
    have := h.isAlgebraic
    rw [← trdeg_eq_one M.C, ← trdeg_add_eq k κ, ← trdeg_add_eq κ E (A := M.C.Ω),
      trdeg_eq_zero (R := k), trdeg_eq_zero (R := E), zero_add, add_zero]
  have := h.faithfulSMul
  exact ⟨⟨E, h.isOpen, htr, h.fg hj, h.mem_cuspGroups hj hX.bot_notMem, h.exists_root hj hX.isProPGroup⟩,
    ‹_›, h, hj⟩

end MainClauses.AnabelianReciprocity.ProP.Cusps.PuncturedModel
