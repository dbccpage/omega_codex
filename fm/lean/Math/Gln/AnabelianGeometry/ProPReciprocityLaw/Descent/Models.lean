import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.ModelCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Universal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter Topology IntermediateField AnabelianReciprocityLaw Forms.Rigidity Models
open scoped Pointwise

variable {p : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X : Extension K}

theorem Models.isGalois_of_isAlgClosed [CharZero K] (h : IsAlgClosed Ω) (ha : Algebra.IsAlgebraic K Ω) :
    IsGalois K Ω :=
  have : IsAlgClosure K Ω := ⟨h, ha⟩
  {}

theorem Models.trdeg_eq (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] :
    Algebra.trdeg K F = Algebra.trdeg K Ω := by
  rw [← trdeg_add_eq K F (A := Ω), trdeg_eq_zero (R := F), add_zero]

theorem Models.fg_of_le (hΩ : Algebra.trdeg K Ω = 1) {F L : IntermediateField K Ω}
    [Algebra.IsAlgebraic F Ω] (hL : L.FG) (h : F ≤ L) : F.FG := by
  let L' := extendScalars h
  have : Algebra.IsAlgebraic L Ω := inferInstanceAs (Algebra.IsAlgebraic L' Ω)
  have : IsFunctionField K L' :=
    (isFunctionField_iff K L).2 ⟨essFiniteType_iff.2 hL, (trdeg_eq L).trans hΩ⟩
  exact essFiniteType_iff.1 ((isFunctionField_iff K F).1 (.of_isAlgebraic K F L')).1

namespace Realization
variable (R : Realization p X)

theorem act_injective : Function.Injective R.act := (injective_iff_map_eq_one _).2 fun e he => by
  have h : e ∈ X.Δ := AlgEquiv.ext fun c =>
    (algebraMap _ R.E).injective ((R.act_algebraMap e c).symm.trans (RingEquiv.congr_fun he _))
  exact congrArg Subtype.val <| (faithfulSMul_iff (α := R.E)).1 inferInstance (⟨e, h⟩ : X.Δ) fun y =>
    (R.act_coe _ y).symm.trans (RingEquiv.congr_fun he y)

variable (Ω) [Algebra R.E Ω] [Algebra (AlgebraicClosure K) Ω] [IsScalarTower K (AlgebraicClosure K) Ω]
  [IsScalarTower (AlgebraicClosure K) R.E Ω]

def functionField : IntermediateField K Ω :=
  ((FixedPoints.subfield R.act.range R.E).map (algebraMap R.E Ω)).toIntermediateField fun c =>
    ⟨algebraMap _ _ (algebraMap K (AlgebraicClosure K) c), by
      rintro ⟨_, e, rfl⟩
      exact (R.act_algebraMap e _).trans (congrArg _ ((X.proj e).commutes c)),
      by simp only [← IsScalarTower.algebraMap_apply]⟩

variable {Ω} in
theorem mem_functionField {x : Ω} :
    x ∈ R.functionField Ω ↔ ∃ y, (∀ e, R.act e y = y) ∧ algebraMap R.E Ω y = x :=
  exists_congr fun y => and_congr_left' <|
    R.act.rangeRestrict_surjective.forall (p := fun e => e • y = y)

variable [IsAlgClosure R.E Ω]

include R in
theorem trdeg_algebraicClosure : Algebra.trdeg K Ω = 1 := by
  rw [← trdeg_add_eq K (AlgebraicClosure K), ← trdeg_add_eq (AlgebraicClosure K) R.E (A := Ω),
    R.trdeg, trdeg_eq_zero, trdeg_eq_zero, zero_add, add_zero]

theorem exists_restriction : Algebra.IsAlgebraic (R.functionField Ω) Ω ∧
    ∃ f : Gal(Ω/R.functionField Ω) →* X.E, Continuous f ∧ Function.Surjective f ∧
      ∀ s y, algebraMap R.E Ω (R.act (f s) y) = s (algebraMap R.E Ω y) := by
  have hF (x : Ω) := R.mem_functionField (x := x)
  generalize R.functionField Ω = F at hF ⊢
  obtain ⟨ψ, hψ⟩ := exists_comp_eq (F := R.E) (algebraMap F Ω) fun a => ((hF a).1 a.2).imp fun _ => And.right
  let _ := ψ.toAlgebra
  have : IsScalarTower F R.E Ω := .of_algebraMap_eq fun a => (hψ a).symm
  let _ : MulSemiringAction X.E R.E := .compHom R.E R.act
  have : IsGaloisGroup X.E F R.E :=
    { faithful := ⟨fun h => R.act_injective (RingEquiv.ext h)⟩
      commutes := ⟨fun e a y => by
        obtain ⟨z, hz, h⟩ := (hF a).1 a.2
        obtain rfl := (algebraMap R.E Ω).injective (h.trans (hψ a).symm)
        exact (map_mul (R.act e) (ψ a) y).trans (congrArg (· * R.act e y) (hz e))⟩
      isInvariant := ⟨fun y hy => ⟨⟨_, (hF _).2 ⟨y, hy, rfl⟩⟩, (algebraMap R.E Ω).injective (hψ _)⟩⟩ }
  have ho (y : R.E) := (MulAction.stabilizer X.E y).isOpen_of_mem_nhds (R.eventually_act_eq y)
  have := Levels.isGalois F ho
  have ha := Algebra.IsAlgebraic.trans F R.E Ω
  have : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed R.E, ha⟩
  obtain ⟨r, hs, hr, -⟩ := exists_galoisRestriction F (IsScalarTower.toAlgHom F R.E Ω)
  let φ := (Levels.galoisEquiv F ho).symm
  exact ⟨ha, φ.toMonoidHom.comp r.toMonoidHom, φ.continuous.comp r.continuous, φ.surjective.comp hs,
    fun s y => (congrArg _ (Levels.galoisEquiv_symm_smul F ho (r s) y)).trans (hr s y)⟩

variable [CharZero K]

theorem fg_functionField : (R.functionField Ω).FG := by
  have := (R.exists_restriction Ω).1
  have hΩ := R.trdeg_algebraicClosure Ω
  obtain ⟨t, ht⟩ : Algebra.Transcendental K Ω := trdeg_ne_zero_iff.1 (hΩ ▸ one_ne_zero)
  have := isGalois_of_isAlgClosed (IsAlgClosure.isAlgClosed R.E) ((trdeg_eq_one_iff_isAlgebraic ht).1 hΩ)
  obtain ⟨S, hS⟩ := R.fg
  have hU := (X.proj.isOpenMap_of_sigmaCompact X.surjective X.continuous).image_mem_nhds
    (S.eventually_all.2 fun y _ => R.eventually_act_eq y)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨L, _, hL⟩ := hU
  obtain ⟨T, rfl⟩ : L.FG := essFiniteType_iff.1 inferInstance
  let A := insert t (algebraMap R.E Ω '' S ∪ algebraMap (AlgebraicClosure K) Ω '' T)
  refine fg_of_le hΩ (fg_adjoin_of_finite A.toFinite) fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := R.mem_functionField.1 hx
  refine mem_of_forall_apply_eq (adjoin K A).toSubfield
    (fun a : K⟮t⟯ => adjoin.mono K _ A (by simp [A]) a.2) fun s hs => ?_
  obtain ⟨σ, hσ⟩ : ∃ σ : GaloisGroup K, ∀ c, algebraMap _ Ω (σ c) = s (algebraMap _ Ω c) :=
    ⟨_, (s.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K)⟩
  obtain ⟨e, he, rfl⟩ := @hL σ fun c => (forall_mem_adjoin_smul_eq_self_iff K σ).2 (fun c hc =>
    (algebraMap _ Ω).injective ((hσ c).trans (hs _ (subset_adjoin K A (.inr (.inr ⟨c, hc, rfl⟩)))))) c c.2
  refine (RingHom.eqOn_field_closure (f := (s : Ω →+* Ω).comp (algebraMap R.E Ω))
    (g := (algebraMap R.E Ω).comp (R.act e).toRingHom) ?_
    (hS.ge fun δ => (R.act_coe δ y).symm.trans (hy δ))).trans (congrArg (algebraMap R.E Ω) (hy e))
  rintro z (⟨c, rfl⟩ | hz)
  · simp [R.act_algebraMap, ← IsScalarTower.algebraMap_apply, hσ]
  · simpa [he z hz] using hs _ (subset_adjoin K A (.inr (.inl ⟨z, hz, rfl⟩)))

omit [IsAlgClosure R.E Ω] in
theorem constants_functionField : algebraicClosure K (R.functionField Ω) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨c, hc⟩ := (Models.isAlgebraic_iff (IsScalarTower.toAlgHom K (AlgebraicClosure K) Ω)).1
    ((mem_algebraicClosure_iff.1 hx).algHom (R.functionField Ω).val)
  obtain ⟨y, hy, e⟩ := R.mem_functionField.1 x.2
  obtain rfl : y = algebraMap _ R.E c :=
    (algebraMap R.E Ω).injective ((e.trans hc.symm).trans (IsScalarTower.algebraMap_apply _ R.E Ω c))
  obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) c).2 <|
    X.surjective.forall.2 fun e => (algebraMap _ R.E).injective ((R.act_algebraMap e c).symm.trans (hy e))
  exact ⟨a, Subtype.ext ((AlgHom.commutes _ a).symm.trans hc)⟩

abbrev curve : FieldCurve K :=
  haveI := (R.exists_restriction Ω).1
  { Ω := Ω
    isAlgClosed := IsAlgClosure.isAlgClosed R.E
    F := R.functionField Ω
    fg := R.fg_functionField Ω
    trdeg := (trdeg_eq _).trans (R.trdeg_algebraicClosure Ω)
    constants := R.constants_functionField Ω
    algebraic := this
    cusps := ∅
    finite := Set.finite_empty }

variable {Ω}

theorem mem_geometric {s : Gal(Ω/R.functionField Ω)} : s ∈ (R.curve Ω).geometric ↔
    ∀ c : AlgebraicClosure K, s (algebraMap _ Ω c) = algebraMap _ Ω c :=
  ((R.curve Ω).mem_geometric s).trans <| by
    simp [Models.isAlgebraic_iff (IsScalarTower.toAlgHom K (AlgebraicClosure K) Ω)]

theorem mem_of_apply_eq [Fact p.Prime] (N : OpenNormalSubgroup (R.curve Ω).geometric)
    (hN : (R.curve Ω).kernel.subgroupOf _ ≤ N.toSubgroup) (hp : IsPGroup p (_ ⧸ N.toSubgroup))
    (s : (R.curve Ω).geometric) (hs : ∀ y, s.1 (algebraMap R.E Ω y) = algebraMap R.E Ω y) : s ∈ N := by
  have := compactSpace_Δ X
  let r : Gal(Ω/R.E) →* Gal(Ω/R.functionField Ω) :=
    .mk' (fun t => .ofRingEquiv (f := t.toRingEquiv) fun a =>
      let ⟨y, _, (e : _ = algebraMap _ Ω a)⟩ := R.mem_functionField.1 a.2
      e ▸ t.commutes y) fun _ _ => rfl
  let ρ := r.codRestrict (R.curve Ω).geometric fun t =>
    R.mem_geometric.2 (t.restrictScalars (AlgebraicClosure K)).commutes
  have hρ : Continuous ρ :=
    (continuous_of_isOpen_stabilizer r (stabilizer_isOpen_of_isIntegral (K := R.E))).subtype_mk _
  refine R.mem_of_stabilizer_le ⟨N.toOpenSubgroup.comap ρ hρ, N.isNormal'.comap ρ⟩
    (isPGroup_quotient_comap ρ hp) (fun w t ht => ?_) (.ofRingEquiv (f := s.1.toRingEquiv) hs)
  have hw : w.ring ∈ (R.curve Ω).places :=
    ⟨w.ne_top, fun x hx => Layers.Places.mem_of_isAlgebraic w.algebraMap_mem (hx.tower_top _)⟩
  exact @hN (ρ t) (mem_kernel rfl hw (mem_inertia hw (ρ t).2 ht))

variable (Ω) in
include R Ω in
theorem nonempty_model [Fact p.Prime] (hΔ : IsProPGroup p X.Δ) : Nonempty (ProModel p X K) := by
  obtain ⟨-, f, hc, hsurj, hf⟩ := R.exists_restriction Ω
  have hθ (s c) : algebraMap _ Ω (X.proj (f s) c) = s (algebraMap _ Ω c) := by
    simpa only [R.act_algebraMap, ← IsScalarTower.algebraMap_apply] using hf s (algebraMap _ R.E c)
  have hgeo : (R.curve Ω).geometric = X.Δ.comap f := Subgroup.ext fun s =>
    R.mem_geometric.trans (by simp [← hθ, AlgEquiv.ext_iff])
  let π := (f.comp (R.curve Ω).geometric.subtype).codRestrict X.Δ fun s => hgeo.le s.2
  have hπ : Continuous π := (hc.comp continuous_subtype_val).subtype_mk _
  have hker : (R.curve Ω).kernel ≤ f.ker := by
    refine kernel_le (isClosed_singleton.preimage hc) fun V hV s hs => ?_
    refine congrArg Subtype.val (R.unramified (V.comap (algebraMap R.E Ω)) (comap_ne_top hV.1)
      (fun c => hV.2 _ ?_) ⟨f s, hgeo.le ((R.curve Ω).inertia_subset_geometric hV hs)⟩
      (smul_valuationSubring_eq_iff.2 fun y => ?_))
    · exact IsScalarTower.algebraMap_apply _ R.E Ω c ▸ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
    · rw [← R.act_coe, ValuationSubring.mem_comap, ValuationSubring.mem_comap, hf]
      exact smul_valuationSubring_eq_iff.1 ((R.curve Ω).smul_eq_of_mem_inertia hs) _
  refine ⟨R.curve Ω, rfl, algebraMap _ Ω, fun x => (IsScalarTower.algebraMap_apply K _ Ω x).symm, f, hc,
    hθ, hgeo ▸ Subgroup.map_comap_eq_self_of_surjective hsurj _, fun s => ⟨fun hs N hN hp => ?_, fun h => ?_⟩⟩
  · exact R.mem_of_apply_eq N hN hp s fun y => (hf s y).symm.trans (by rw [hs, map_one]; rfl)
  have := compactSpace_Δ X
  refine congrArg Subtype.val (eq_of_forall_mk_eq (x := π s) (y := 1) fun N => ?_)
  exact (QuotientGroup.eq_one_iff _).2 <| h ⟨N.toOpenSubgroup.comap π hπ, N.isNormal'.comap π⟩
    (fun t ht => Subgroup.ker_le_comap π N.toSubgroup (Subtype.ext (hker ht)))
    (isPGroup_quotient_comap π (hΔ N))

end Realization

theorem modelOfRealization (p : ℕ) [Fact p.Prime] : ModelOfRealization p := fun K _ _ _ hΔ R =>
  let _ : Algebra K R.E := ((algebraMap _ R.E).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R.E := .of_algebraMap_eq' rfl
  R.nonempty_model (AlgebraicClosure R.E) hΔ

end MainClauses.AnabelianReciprocity.ProP.Descent
