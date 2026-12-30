import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Places
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Schemes

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Topology IntermediateField AnabelianReciprocityLaw AnabelianReciprocityLaw.Layers.Places
open scoped Pointwise

namespace Descent.Models

section galois
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem exists_comp_eq {A : Type} [Ring A] (φ : A →+* Ω)
    (h : ∀ a, φ a ∈ Set.range (algebraMap F Ω)) : ∃ ψ : A →+* F, ∀ a, algebraMap F Ω (ψ a) = φ a :=
  let e := (algebraMap F Ω).rangeRestrictFieldEquiv
  ⟨e.symm.toRingHom.comp (φ.codRestrict _ h),
    fun a => congrArg Subtype.val (e.apply_symm_apply ⟨φ a, h a⟩)⟩

theorem isAlgebraic_iff {κ : Type} [Field κ] [Algebra F κ] [IsAlgClosure F κ] (j : κ →ₐ[F] Ω)
    {x : Ω} : IsAlgebraic F x ↔ ∃ c, j c = x :=
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed F
  ⟨fun h => h.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) j,
    fun ⟨c, hc⟩ => hc ▸ (Algebra.IsAlgebraic.isAlgebraic c).algHom j⟩

theorem comap_ne_top [Algebra.IsAlgebraic F Ω] {V : ValuationSubring Ω} (hV : V ≠ ⊤) :
    V.comap (algebraMap F Ω) ≠ ⊤ := fun h => hV <| top_unique fun x _ =>
  mem_of_isAlgebraic (V := V) (fun c : F => h.ge (ValuationSubring.mem_top c))
    (Algebra.IsAlgebraic.isAlgebraic x)

variable [IsGalois F Ω]

theorem mem_of_forall_apply_eq (L : Subfield Ω) (hL : ∀ a, algebraMap F Ω a ∈ L) {x : Ω}
    (h : ∀ s : Gal(Ω/F), (∀ y ∈ L, s y = y) → s x = x) : x ∈ L :=
  (InfiniteGalois.fixedField_fixingSubgroup (L.toIntermediateField hL)).le
    fun s => h s fun y hy => s.2 ⟨y, hy⟩

theorem exists_mem_smul_eq {H : Subgroup Gal(Ω/F)} (hH : IsClosed (H : Set Gal(Ω/F)))
    {V W : ValuationSubring Ω} (h : ∀ x ∈ fixedField H, x ∈ V ↔ x ∈ W) : ∃ s ∈ H, s • V = W := by
  obtain ⟨s, hs⟩ := exists_smul_eq_of_comap_eq (F := fixedField H) (V := V) (W := W) rfl
    (SetLike.ext fun x : fixedField H => (h x x.2).symm)
  exact ⟨s.restrictScalars F, (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩).le s.commutes, hs⟩

end galois

section inertia
variable {k : Type} [Field k] (C : FieldCurve k) {V : ValuationSubring C.Ω} {s : Gal(C.Ω/C.F)}

theorem trdeg_eq_one : Algebra.trdeg k C.Ω = 1 := by
  rw [← trdeg_add_eq k C.F, C.trdeg, trdeg_eq_zero, add_zero]

theorem compactSpace_geometric [CharZero k] : CompactSpace C.geometric :=
  isCompact_iff_compactSpace.1 C.isClosed_geometric.isCompact

variable {C}

open Polynomial in
theorem exists_value (hV : V ∈ C.places) {x : C.Ω} (hx : x ∈ V) :
    ∃ c, IsAlgebraic k c ∧ V.valuation (x - c) < 1 := by
  by_contra! h
  have := (Forms.Rigidity.trdeg_eq_one_iff_isAlgebraic (k := k) (x := x)
    fun hx => by simpa using h x hx).1 (trdeg_eq_one C)
  have hk (c : k) : algebraMap k C.Ω c ∈ V := hV.2 _ (isAlgebraic_algebraMap c)
  refine comap_ne_top (F := k⟮x⟯) hV.1 (top_unique fun a _ => ?_)
  obtain ⟨f, g, ha⟩ := (mem_adjoin_simple_iff k _).1 a.2
  change a.1 ∈ V
  rw [ha, div_eq_mul_inv]
  refine mul_mem ?_ ?_
  · rw [aeval_def, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hk _) (pow_mem hx _)
  rw [(IsAlgClosed.splits _).aeval_eq_prod_aroots, mul_inv, ← map_inv₀, ← Multiset.prod_map_inv]
  refine mul_mem (hk _) (multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun c hc => ?_))
  rw [← V.valuation_le_one_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ (h c ⟨g, mem_aroots.1 hc⟩)

theorem mem_inertia (hV : V ∈ C.places) (hs : s ∈ C.geometric) (h : s • V = V) : s ∈ C.inertia V := by
  intro x hx
  obtain ⟨c, hc, h₁⟩ := exists_value hV hx
  have h₂ := (valuation_smul_lt_one_iff s V (s (x - c))).2 (by rwa [s.symm_apply_apply])
  rw [h, map_sub, (C.mem_geometric s).1 hs c hc] at h₂
  simpa using V.valuation.map_sub_lt h₂ h₁

theorem mem_kernel (hC : C.cusps = ∅) (hV : V ∈ C.places) (hs : s ∈ C.inertia V) : s ∈ C.kernel :=
  subset_closure (Subgroup.subset_closure ⟨V, hV, by simp [hC], hs⟩)

theorem kernel_le {H : Subgroup Gal(C.Ω/C.F)} (hH : IsClosed (H : Set Gal(C.Ω/C.F)))
    (h : ∀ V ∈ C.places, ∀ s ∈ C.inertia V, s ∈ H) : C.kernel ≤ H :=
  Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun s ⟨V, hV, _, hs⟩ => h V hV s hs) hH

variable {n : ℕ} [NeZero n] {r : C.Ω}

theorem exists_apply_eq_mul (h : s (r ^ n) = r ^ n) : ∃ ζ, IsAlgebraic k ζ ∧ ζ ^ n = 1 ∧ s r = ζ * r := by
  obtain rfl | hr := eq_or_ne r 0
  · exact ⟨1, isAlgebraic_one, by simp⟩
  have hζ : (s r / r) ^ n = 1 := by rw [div_pow, ← map_pow, h, div_self (pow_ne_zero n hr)]
  exact ⟨_, .of_pow (NeZero.pos n) (hζ ▸ isAlgebraic_one), hζ, (div_mul_cancel₀ _ hr).symm⟩

theorem pow_apply_root (hs : s ∈ C.geometric) (h : s (r ^ n) = r ^ n) : (s ^ n) r = r := by
  obtain ⟨ζ, hk, hζ, hr⟩ := exists_apply_eq_mul h
  have (m : ℕ) : (s ^ m) r = ζ ^ m * r := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, (C.mem_geometric s).1 hs ζ hk, hr]
      ring
  rw [this, hζ, one_mul]

theorem inertia_apply_root (hV : V ∈ C.places) (hs : s ∈ C.inertia V) (h : s (r ^ n) = r ^ n)
    {u : C.Ω} (hu : s u = u) (hv : V.valuation r = V.valuation u) : s r = r := by
  obtain rfl | h0 := eq_or_ne r 0
  · simp
  obtain ⟨ζ, hk, -, hr⟩ := exists_apply_eq_mul h
  have h₁ : V.valuation (r / u) = 1 := by rw [map_div₀, ← hv, div_self (by simpa)]
  have h₂ := hs _ (V.mem_of_valuation_le_one _ h₁.le)
  rw [map_div₀, hu, hr, mul_div_assoc, ← sub_one_mul, map_mul, h₁, mul_one,
    valuation_lt_one_iff] at h₂
  rw [hr, sub_eq_zero.1 (h₂.resolve_right (not_not.2 (hV.2 _ (hk.sub isAlgebraic_one).inv))), one_mul]

end inertia

theorem compactSpace_Δ {K : Type} [Field K] (X : Extension K) : CompactSpace X.Δ :=
  isCompact_iff_compactSpace.1 (isClosed_singleton.preimage X.continuous).isCompact

end Descent.Models

namespace ProModel
open Descent Descent.Models

variable {p : ℕ} {K k : Type} [Field K] [Field k] [Algebra K k] {X : Extension K} (M : ProModel p X k)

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

theorem inertia_apply {V : ValuationSubring M.C.Ω} (hV : V ∈ M.C.places) {s : Gal(M.C.Ω/M.C.F)}
    (hs : s ∈ M.C.inertia V) (y : E) : s (algebraMap E M.C.Ω y) = algebraMap E M.C.Ω y := by
  let t : M.C.geometric := ⟨s, M.C.inertia_subset_geometric hV hs⟩
  have ht : M.geometricHom t = 1 := Subtype.ext (M.kernel_le_ker (mem_kernel M.cusps hV hs))
  exact (h.map_smul t y).symm.trans (by rw [ht, one_smul])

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

theorem exists_finite {U : Set X.E} (hU : U ∈ 𝓝 1) : ∃ S : Set E, S.Finite ∧ ∀ ε : E ≃+* E,
    (∀ y ∈ S, ε y = y) → (∀ y c, algebraMap E M.C.Ω y = algebraMap k M.C.Ω c → ε y = y) →
      ∃ s, M.f s ∈ U ∧ ∀ y, algebraMap E M.C.Ω (ε y) = s (algebraMap E M.C.Ω y) := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hU)
  let H := N.toOpenSubgroup.comap M.f M.continuous
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField M.C.F M.C.Ω, L.fixingSubgroup = H.toSubgroup :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩⟩
  have := (InfiniteGalois.isOpen_iff_finite L).1 (hL ▸ H.isOpen)
  have := essFiniteType_iff.2 M.C.fg
  obtain ⟨S, hS⟩ : (L.restrictScalars k).FG :=
    essFiniteType_iff.1 (Algebra.EssFiniteType.comp k M.C.F L)
  refine ⟨_, S.finite_toSet.preimage (algebraMap E M.C.Ω).injective.injOn, fun ε hε hk => ?_⟩
  have : IsAlgClosure E M.C.Ω := ⟨inferInstance, h.isAlgebraic⟩
  obtain ⟨s, hs⟩ : ∃ s : M.C.Ω ≃+* M.C.Ω, ∀ y, s (algebraMap E _ y) = algebraMap E _ (ε y) :=
    ⟨_, IsAlgClosure.equivOfEquiv_algebraMap M.C.Ω M.C.Ω ε⟩
  have hfix (x) (hx : x ∈ L) : s x = x := by
    refine RingHom.eqOn_field_closure (f := s.toRingHom) (g := .id _) (fun x hx => ?_) (hS.ge hx)
    obtain ⟨y, rfl⟩ := h.mem_range x fun t _ ht =>
      hL.ge (Subgroup.ker_le_comap M.f N.toSubgroup ht) ⟨x, hS.le (Subfield.subset_closure hx)⟩
    exact (hs y).trans (congrArg _ (hx.elim (fun ⟨c, hc⟩ => hk y c hc.symm) (hε y)))
  let t : Gal(M.C.Ω/M.C.F) := .ofRingEquiv (f := s) fun a => hfix _ (L.algebraMap_mem a)
  exact ⟨t, interior_subset (hN (hL.le fun x => hfix x x.2 : t ∈ H.toSubgroup)), fun y => (hs y).symm⟩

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

theorem unramified (V : ValuationSubring E) (hV : V ≠ ⊤) (hκ : ∀ c, algebraMap κ E c ∈ V) (γ : X.Δ)
    (hγ : γ • V = V) : γ = 1 := by
  obtain ⟨W, rfl⟩ := exists_comap_eq (algebraMap E M.C.Ω) V
  obtain ⟨s, rfl⟩ := M.geometricHom_surjective γ
  have hW : W ∈ M.C.places := ⟨fun e => hV (top_unique fun _ _ => e.ge trivial), fun x hx =>
    let ⟨c, hc⟩ := (isAlgebraic_iff j).1 hx; (hj c).trans hc ▸ hκ c⟩
  obtain ⟨t, ⟨ht, hf⟩, e⟩ := exists_mem_smul_eq (H := M.C.geometric ⊓ M.f.ker) (V := s.1 • W) (W := W)
    (M.C.isClosed_geometric.inter (isClosed_singleton.preimage M.continuous)) fun x hx => by
      obtain ⟨y, rfl⟩ := h.mem_range x fun t ht hf => hx ⟨t, ht, hf⟩
      have := SetLike.ext_iff.1 hγ y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_comap, ← map_inv,
        h.map_smul] at this
      exact (mem_smul_iff _ _ _).trans this
  exact Subtype.ext <| (M.f.ker.mul_mem_cancel_left hf).1 <| M.kernel_le_ker <|
    mem_kernel M.cusps hW (mem_inertia hW (mul_mem ht s.2) ((mul_smul _ _ _).trans e))

theorem exists_root [NeZero p] (hΔ : ∀ N : OpenNormalSubgroup X.Δ, IsPGroup p (X.Δ ⧸ N.toSubgroup))
    (f : E) (hf : ∀ V : ValuationSubring E, V ≠ ⊤ → (∀ c, algebraMap κ E c ∈ V) →
      ∃ u, V.valuation f = V.valuation u ^ p) : ∃ u, f = u ^ p := by
  have := h.isAlgebraic
  have := compactSpace_geometric M.C
  have := compactSpace_Δ X
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E M.C.Ω f) (NeZero.pos p)
  have ho := stabilizer_isOpen_of_isIntegral (K := M.C.F) r
  have hker : M.C.kernel ≤ MulAction.stabilizer _ r := by
    refine kernel_le (Subgroup.isClosed_of_isOpen _ ho) fun V hV s hs => ?_
    obtain ⟨u, hu⟩ := hf (V.comap (algebraMap E M.C.Ω)) (comap_ne_top hV.1) fun c =>
      hV.2 _ ((isAlgebraic_iff j).2 ⟨c, (hj c).symm⟩)
    have e : (V.comap (algebraMap E M.C.Ω)).valuation.IsEquiv (V.valuation.comap (algebraMap E _)) :=
      Valuation.isEquiv_iff_val_lt_one.2 (valuation_comap_lt_one_iff V _ _)
    rw [← map_pow, e.eq_iff, Valuation.comap_apply, ← hr, map_pow, map_pow,
      pow_left_inj₀ zero_le zero_le (NeZero.ne p)] at hu
    exact inertia_apply_root (n := p) hV hs (hr ▸ h.inertia_apply hV hs f) (h.inertia_apply hV hs u) hu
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

theorem exists_universalCover [NeZero p]
    (hΔ : ∀ N : OpenNormalSubgroup X.Δ, IsPGroup p (X.Δ ⧸ N.toSubgroup)) {κ : Type} [Field κ]
    [Algebra k κ] [IsAlgClosure k κ] (j : κ →ₐ[k] M.C.Ω) :
    ∃ (Y : UniversalCover p κ X.Δ) (_ : Algebra Y.E M.C.Ω), M.IsCover Y.E ∧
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
  exact ⟨⟨E, h.isOpen, htr, h.fg hj, h.unramified hj, h.exists_root hj hΔ⟩, ‹_›, h, hj⟩

end ProModel
end MainClauses.AnabelianReciprocity.ProP
