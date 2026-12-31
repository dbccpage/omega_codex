import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Universal
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Models

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps.PuncturedRealization
open Filter Topology IntermediateField Forms.Rigidity Descent Descent.Models
open AnabelianReciprocityLaw hiding Place
open MulAction (stabilizer)
open scoped Pointwise

variable {p : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X : Extension K} (R : PuncturedRealization p X)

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

def cusps : Set (ValuationSubring (R.functionField Ω)) :=
  (·.ring.comap (algebraMap _ Ω)) '' {w : Place (AlgebraicClosure K) Ω | stabilizer X.Δ (w.under R.E).ring ≠ ⊥}

variable [Fact p.Prime] (hX : IsProHyperbolic p X)

omit [CharZero K] in
include hX in
theorem finite_cusps : (R.cusps Ω).Finite := by
  obtain ⟨ψ, hψ⟩ := exists_comp_eq (F := R.F) (algebraMap (R.functionField Ω) Ω) fun a =>
    let ⟨y, hy, e⟩ := R.mem_functionField.1 a.2
    ⟨⟨y, R.mem_level_top.2 fun δ => (R.act_coe δ y).symm.trans (hy δ)⟩, e⟩
  refine ((R.finite_under_cusps hX).image (·.ring.comap ψ)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, ⟨_, hw, rfl⟩, SetLike.ext fun a => iff_of_eq (congrArg (· ∈ w.ring) (hψ a))⟩

abbrev curve : FieldCurve K :=
  haveI := (R.exists_restriction Ω).1
  { Ω := Ω
    isAlgClosed := IsAlgClosure.isAlgClosed R.E
    F := R.functionField Ω
    fg := R.fg_functionField Ω
    trdeg := (trdeg_eq _).trans (R.trdeg_algebraicClosure Ω)
    constants := R.constants_functionField Ω
    algebraic := this
    cusps := R.cusps Ω
    finite := R.finite_cusps Ω hX }

variable {Ω}

theorem mem_geometric {s : Gal(Ω/R.functionField Ω)} : s ∈ (R.curve Ω hX).geometric ↔
    ∀ c : AlgebraicClosure K, s (algebraMap _ Ω c) = algebraMap _ Ω c :=
  ((R.curve Ω hX).mem_geometric s).trans <| by
    simp [Models.isAlgebraic_iff (IsScalarTower.toAlgHom K (AlgebraicClosure K) Ω)]

theorem ring_mem_places (w : Place (AlgebraicClosure K) Ω) : w.ring ∈ (R.curve Ω hX).places :=
  ⟨w.ne_top, fun _ hx => Layers.Places.mem_of_isAlgebraic w.algebraMap_mem (hx.tower_top _)⟩

theorem exists_ring_eq {V : ValuationSubring Ω} (hV : V ∈ (R.curve Ω hX).places) :
    ∃ w : Place (AlgebraicClosure K) Ω, w.ring = V :=
  ⟨⟨V, hV.1, fun c => hV.2 _ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap⟩, rfl⟩

section restriction
variable {R} {f : Gal(Ω/R.functionField Ω) →* X.E}
  (hf : ∀ s y, algebraMap R.E Ω (R.act (f s) y) = s (algebraMap R.E Ω y))
include hf

omit [IsAlgClosure R.E Ω] [CharZero K] [Fact p.Prime] in
theorem algebraMap_proj (s c) : algebraMap _ Ω (X.proj (f s) c) = s (algebraMap _ Ω c) := by
  simpa only [R.act_algebraMap, ← IsScalarTower.algebraMap_apply] using hf s (algebraMap _ R.E c)

theorem geometric_eq : (R.curve Ω hX).geometric = X.Δ.comap f := Subgroup.ext fun s =>
  (R.mem_geometric hX).trans (by simp [← algebraMap_proj hf, AlgEquiv.ext_iff])

variable (onto : Function.Surjective f)
include onto

theorem map_inertiaGroup (w : Place (AlgebraicClosure K) Ω) :
    ((R.curve Ω hX).inertiaGroup w.ring).map f = (stabilizer X.Δ (w.under R.E).ring).map X.Δ.subtype := by
  have hw := R.ring_mem_places hX w
  have key {s} {γ : X.Δ} (e : f s = γ) : γ ∈ stabilizer X.Δ (w.under R.E).ring ↔
      ∀ y, algebraMap R.E Ω y ∈ w.ring ↔ s (algebraMap R.E Ω y) ∈ w.ring := by
    simp only [← hf, e, R.act_coe]
    exact smul_valuationSubring_eq_iff
  apply le_antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨f s, (geometric_eq hX hf).le ((R.curve Ω hX).inertia_subset_geometric hw hs)⟩,
      (key rfl).2 fun _ => smul_valuationSubring_eq_iff.1 ((R.curve Ω hX).smul_eq_of_mem_inertia hs) _, rfl⟩
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨s, hs⟩ := onto γ
  obtain ⟨t, ht, e⟩ := Universal.exists_smul_eq_self
    (fun a : R.functionField Ω => (R.mem_functionField.1 a.2).imp fun _ => And.right) ((key hs).1 hγ)
  have same : f t = γ := R.act_injective <| RingEquiv.ext fun y =>
    (algebraMap R.E Ω).injective (by rw [← hs, hf, hf, e])
  exact ⟨t, mem_inertia hw ((geometric_eq hX hf).ge (show f t ∈ X.Δ from same ▸ γ.2)) ht, same⟩

theorem stabilizer_eq_bot_iff (w : Place (AlgebraicClosure K) Ω) :
    stabilizer X.Δ (w.under R.E).ring = ⊥ ↔ (R.curve Ω hX).inertiaGroup w.ring ≤ f.ker := by
  rw [← Subgroup.map_eq_bot_iff, map_inertiaGroup hX hf onto,
    Subgroup.map_eq_bot_iff_of_injective _ X.Δ.subtype_injective]

end restriction

include hX in
theorem comap_mem_cusps {w : Place (AlgebraicClosure K) Ω} :
    w.ring.comap (algebraMap _ Ω) ∈ R.cusps Ω ↔ stabilizer X.Δ (w.under R.E).ring ≠ ⊥ := by
  refine ⟨fun ⟨v, hv, e⟩ hw => hv ?_, fun h => ⟨w, h, rfl⟩⟩
  obtain ⟨-, f, -, onto, hf⟩ := R.exists_restriction Ω
  obtain ⟨s, hs⟩ := (R.curve Ω hX).exists_smul_eq e.symm
  rw [stabilizer_eq_bot_iff hX hf onto] at hw ⊢
  intro t ht
  simpa [mul_assoc, inv_mul_eq_one] using hw (((R.curve Ω hX).mem_inertia_smul s t).1 (hs ▸ ht))

theorem mem_of_apply_eq (N : OpenNormalSubgroup (R.curve Ω hX).geometric)
    (hN : (R.curve Ω hX).kernel.subgroupOf _ ≤ N.toSubgroup) (hp : IsPGroup p (_ ⧸ N.toSubgroup))
    (s : (R.curve Ω hX).geometric) (hs : ∀ y, s.1 (algebraMap R.E Ω y) = algebraMap R.E Ω y) : s ∈ N := by
  let r : Gal(Ω/R.E) →* Gal(Ω/R.functionField Ω) :=
    .mk' (fun t => .ofRingEquiv (f := t.toRingEquiv) fun a =>
      let ⟨y, _, (e : _ = algebraMap _ Ω a)⟩ := R.mem_functionField.1 a.2
      e ▸ t.commutes y) fun _ _ => rfl
  let ρ := r.codRestrict (R.curve Ω hX).geometric fun t =>
    (R.mem_geometric hX).2 (t.restrictScalars (AlgebraicClosure K)).commutes
  have hρ : Continuous ρ :=
    (continuous_of_isOpen_stabilizer r (stabilizer_isOpen_of_isIntegral (K := R.E))).subtype_mk _
  refine R.mem_of_stabilizer_le ⟨N.toOpenSubgroup.comap ρ hρ, N.isNormal'.comap ρ⟩
    (isPGroup_quotient_comap ρ hp) (fun w bot t ht => ?_) (.ofRingEquiv (f := s.1.toRingEquiv) hs)
  have hw := R.ring_mem_places hX w
  exact @hN (ρ t) <| subset_closure <| Subgroup.subset_closure
    ⟨_, hw, fun h => (R.comap_mem_cusps hX).1 h bot, mem_inertia hw (ρ t).2 ht⟩

variable (Ω) in
theorem exists_model : ∃ M : PuncturedModel p X K, M.C = R.curve Ω hX := by
  obtain ⟨-, f, hc, onto, hf⟩ := R.exists_restriction Ω
  have hgeo := geometric_eq hX hf
  let π := (f.comp (R.curve Ω hX).geometric.subtype).codRestrict X.Δ fun s => hgeo.le s.2
  have hπ : Continuous π := (hc.comp continuous_subtype_val).subtype_mk _
  have hker : (R.curve Ω hX).kernel ≤ f.ker := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (isClosed_singleton.preimage hc)
    rintro s ⟨V, hV, point, hs⟩
    obtain ⟨w, rfl⟩ := R.exists_ring_eq hX hV
    exact (stabilizer_eq_bot_iff hX hf onto w).1 ((R.comap_mem_cusps hX).not_left.1 point) hs
  refine ⟨⟨R.curve Ω hX, algebraMap _ Ω, fun x => (IsScalarTower.algebraMap_apply K _ Ω x).symm, f, hc,
    algebraMap_proj hf, hgeo ▸ Subgroup.map_comap_eq_self_of_surjective onto _,
    fun s => ⟨fun hs N hN hp => ?_, fun h => ?_⟩, Set.ext fun I => (R.mem_cuspGroups I).trans ⟨?_, ?_⟩⟩, rfl⟩
  · exact R.mem_of_apply_eq hX N hN hp s fun y => (hf s y).symm.trans (by rw [hs, map_one]; rfl)
  · refine congrArg Subtype.val (eq_of_forall_mk_eq (x := π s) (y := 1) fun N => ?_)
    exact (QuotientGroup.eq_one_iff _).2 <| h ⟨N.toOpenSubgroup.comap π hπ, N.isNormal'.comap π⟩
      (fun t ht => Subgroup.ker_le_comap π N.toSubgroup (Subtype.ext (hker ht)))
      (isPGroup_quotient_comap π (hX.isProPGroup N))
  · rintro ⟨ne, v, rfl⟩
    obtain ⟨w, hw⟩ := v.exists_over (IsScalarTower.toAlgHom _ R.E Ω)
    obtain rfl : w.under R.E = v := Place.ext (SetLike.ext hw)
    exact ⟨_, R.ring_mem_places hX w, (R.comap_mem_cusps hX).2 fun h => ne (by rw [h, Subgroup.map_bot]),
      congrArg SetLike.coe (map_inertiaGroup hX hf onto w).symm⟩
  · rintro ⟨V, hV, cusp, e⟩
    obtain ⟨w, rfl⟩ := R.exists_ring_eq hX hV
    obtain rfl := SetLike.coe_injective (e.trans (congrArg SetLike.coe (map_inertiaGroup hX hf onto w)))
    exact ⟨mt (Subgroup.map_eq_bot_iff_of_injective _ X.Δ.subtype_injective).1 ((R.comap_mem_cusps hX).1 cusp), _, rfl⟩

theorem nonempty_model (R : PuncturedRealization p X) (hX : IsProHyperbolic p X) : Nonempty (PuncturedModel p X K) :=
  let _ : Algebra K R.E := ((algebraMap _ R.E).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R.E := .of_algebraMap_eq' rfl
  (R.exists_model (AlgebraicClosure R.E) hX).nonempty

end MainClauses.AnabelianReciprocity.ProP.Cusps.PuncturedRealization
