import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Valuations
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Genus
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.ModelCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GaloisActionOnPuncturedCurveGroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedSurfaceGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Function MulAction Forms.Rigidity Descent
open scoped Pointwise

attribute [local instance] Levels.compactSpace_openSubgroup

namespace CuspFilling₂

variable {p : ℕ} {k F E G Q : Type} [Field k] [Field F] [Algebra k F] [Group G] [MulSemiringAction G F]
  [SMulCommClass G k F]

variable (k F G) in
abbrev invariants : IntermediateField k F := FixedPoints.intermediateField G

instance instIsGaloisGroupSubtypeMemIntermediateFieldInvariantsOfFaithfulSMul [FaithfulSMul G F] : IsGaloisGroup G (invariants k F G) F where
  faithful := inferInstance
  commutes := ⟨fun γ c y => by simp [Algebra.smul_def, show γ • c.1 = c.1 from c.2 γ]⟩
  isInvariant := ⟨fun y h => ⟨⟨y, h⟩, rfl⟩⟩

theorem trdeg_eq (L : IntermediateField k F) [Algebra.IsAlgebraic L F] : Algebra.trdeg k L = Algebra.trdeg k F := by
  rw [← trdeg_add_eq k L (A := F), trdeg_eq_zero (R := L), add_zero]

theorem smul_root [IsAlgClosed k] (L : IntermediateField k F) [IsFunctionField k L] [Algebra.IsAlgebraic L F]
    {w : Place k F} {γ : G} (hγ : γ • w.ring = w.ring) {n : ℕ} (hn : 0 < n) {r u : F} (h : γ • r ^ n = r ^ n)
    (hu : γ • u = u) (hv : w.ring.valuation r = w.ring.valuation u) : γ • r = r := by
  obtain rfl | h0 := eq_or_ne r 0
  · simp
  have hk : IsAlgebraic k (γ • r / r) := .of_pow hn <| by
    rw [div_pow, ← smul_pow', h, div_self (pow_ne_zero n h0)]
    exact isAlgebraic_one
  have h₁ : w.ring.valuation (r / u) = 1 := by rw [map_div₀, ← hv, div_self (by simpa)]
  have h₂ : w.ring.valuation (γ • (r / u) - r / u) < 1 := Universal.valuation_sub_lt_one L w
    (MulSemiringAction.toAlgHom k F γ) (smul_valuationSubring_eq_iff.1 hγ) (w.ring.mem_of_valuation_le_one _ h₁.le)
  rw [smul_div₀', hu, ← div_mul_div_cancel₀ (a := γ • r) h0, ← sub_one_mul, map_mul, h₁, mul_one,
    AnabelianReciprocityLaw.Layers.Places.valuation_lt_one_iff, sub_eq_zero, div_eq_one_iff_eq h0] at h₂
  exact h₂.resolve_right (not_not.2 (AnabelianReciprocityLaw.Layers.Places.mem_of_isAlgebraic w.algebraMap_mem (hk.sub isAlgebraic_one).inv))

variable [Group Q] [Field E] [Algebra k E] [MulSemiringAction Q E]

structure IsQuotient (q : G →* Q) (φ : E →ₐ[k] F) : Prop where
  map_smul : ∀ x y, φ (q x • y) = x • φ y
  exists_eq : ∀ y : F, (∀ x ∈ q.ker, x • y = y) → ∃ y', φ y' = y

variable {q : G →* Q} {φ : E →ₐ[k] F}

omit [SMulCommClass G k F] in
theorem IsQuotient.smul_eq_iff (h : IsQuotient q φ) {x : G} {y : E} : q x • y = y ↔ x • φ y = φ y :=
  φ.injective.eq_iff.symm.trans (h.map_smul x y).congr_left

variable [TopologicalSpace G] [IsTopologicalGroup G]

variable (k F G) in
def inertia : Subgroup G := (Subgroup.closure {x : G | ∃ w : Place k F, x • w.ring = w.ring}).topologicalClosure

omit [SMulCommClass G k F] in
theorem mem_inertia {x : G} {w : Place k F} (h : x • w.ring = w.ring) : x ∈ inertia k F G :=
  subset_closure (Subgroup.subset_closure ⟨w, h⟩)

variable [CompactSpace G] (isOpen : ∀ y : F, IsOpen (stabilizer G y : Set G))
include isOpen

omit [SMulCommClass G k F] in
theorem IsQuotient.unramified (h : IsQuotient q φ) (ker : q.ker = inertia k F G) (v : Place k E) {x : G}
    (hx : q x • v.ring = v.ring) : q x = 1 := by
  obtain ⟨w, hw⟩ := Place.exists_over φ v
  have : CompactSpace q.ker := isCompact_iff_compactSpace.1 (ker ▸ isClosed_closure.isCompact)
  obtain ⟨δ, hδ⟩ := AnabelianReciprocityLaw.Degeneration.Line.exists_mapsTo (Γ := q.ker) (V := w.ring) (V' := x⁻¹ • w.ring)
    (fun y => (isOpen y).preimage continuous_subtype_val) fun y hy => by
      obtain ⟨y, rfl⟩ := h.exists_eq y (Subtype.forall.1 hy)
      rw [ValuationSubring.mem_inv_pointwise_smul_iff, ← h.map_smul, hw, hw]
      exact (smul_valuationSubring_eq_iff.1 hx y).1
  refine (q.ker.mul_mem_cancel_right δ.2).1 <| ker.ge <| mem_inertia (w := w) <|
    AnabelianReciprocityLaw.Degeneration.Line.smul_eq_of_mapsTo isOpen fun y hy => ?_
  rw [mul_smul]
  exact ValuationSubring.mem_inv_pointwise_smul_iff.1 (hδ y hy)

variable [FaithfulSMul G F]

theorem isFunctionField (trdeg : Algebra.trdeg k F = 1) (fg : (invariants k F G).FG) (V : OpenSubgroup G) :
    IsFunctionField k (invariants k F V.toSubgroup) := by
  have := Levels.isGalois (invariants k F G) isOpen
  have := (isFunctionField_iff k _).2 ⟨IntermediateField.essFiniteType_iff.2 fg, (trdeg_eq _).trans trdeg⟩
  have : FiniteDimensional (invariants k F G) (invariants (invariants k F G) F V.toSubgroup) := by
    refine .of_finrank_pos ?_
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, Levels.fixingSubgroup_fixedPoints _ isOpen V.isClosed,
      Subgroup.index_map_of_bijective (Levels.toAlgAut_bijective _ isOpen)]
    exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  exact IsFunctionField.of_finite k (invariants k F G) (invariants (invariants k F G) F V.toSubgroup)

variable [NeZero p] [IsAlgClosed k] [IsFunctionField k (invariants k F G)] (ker : q.ker = inertia k F G)
  (root : ∀ f : F, (∀ w : Place k F, ∃ u, w.ring.valuation f = w.ring.valuation u ^ p) → ∃ u, f = u ^ p)
include ker root

theorem IsQuotient.exists_root (h : IsQuotient q φ) (f : E) (hf : ∀ V : ValuationSubring E, V ≠ ⊤ →
    (∀ c, algebraMap k E c ∈ V) → ∃ u, V.valuation f = V.valuation u ^ p) : ∃ u, f = u ^ p := by
  have := Levels.isGalois (invariants k F G) isOpen
  have key (w : Place k F) : ∃ u, w.ring.valuation (φ f) = w.ring.valuation (φ u) ^ p := by
    obtain ⟨u, hu⟩ := hf (w.ring.comap φ.toRingHom) (fun top => Models.comap_ne_top (F := invariants k F G) w.ne_top <|
      top_unique fun y _ => (h.exists_eq y fun x _ => y.2 x).elim fun z hz =>
        show y.1 ∈ w.ring from hz ▸ top.ge (ValuationSubring.mem_top z)) (by simp [w.algebraMap_mem])
    rw [← map_pow, (Universal.isEquiv_comap _ w.ring φ.toRingHom (ValuationSubring.valuation_le_one_iff _)).eq_iff] at hu
    exact ⟨u, by simpa using hu⟩
  obtain ⟨r, hr⟩ := root (φ f) fun w => (key w).elim fun _ hu => ⟨_, hu⟩
  suffices inertia k F G ≤ stabilizer G r by
    obtain ⟨u, rfl⟩ := h.exists_eq r (ker.trans_le this)
    exact ⟨u, φ.injective (hr.trans (map_pow φ u p).symm)⟩
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun γ ⟨w, hw⟩ => ?_)
    (Subgroup.isClosed_of_isOpen _ (isOpen r))
  have fixed (y : E) : γ • φ y = φ y := by rw [← h.map_smul, show q γ = 1 from ker.ge (mem_inertia hw), one_smul]
  obtain ⟨u, hu⟩ := key w
  rw [hr, map_pow, pow_left_inj₀ zero_le zero_le (NeZero.ne p)] at hu
  exact smul_root (invariants k F G) hw (NeZero.pos p) (hr ▸ fixed f) (fixed u) hu

theorem exists_cover [TopologicalSpace Q] [T2Space Q] (trdeg : Algebra.trdeg k F = 1) (continuous : Continuous q)
    (onto : Surjective q) : ∃ (Z : UniversalCover p k Q) (φ : Z.E →ₐ[k] F), IsQuotient q φ := by
  obtain ⟨E, _, _, _, φ, h, trdeg⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : MulSemiringAction Q E)
      (φ : E →ₐ[k] F), IsQuotient q φ ∧ Algebra.trdeg k E = 1 := by
    let L := invariants k F q.ker
    have : CompactSpace q.ker := isCompact_iff_compactSpace.1 (ker ▸ isClosed_closure.isCompact)
    have := Levels.isGalois (G := q.ker) (invariants k F q.ker) fun y => (isOpen y).preimage continuous_subtype_val
    have : IsInvariantSubfield G L.toSubfield := ⟨fun δ y hy x => by
      have : (δ⁻¹ * x * δ) • y = y := hy ⟨_, q.normal_ker.conj_mem' _ x.2 δ⟩
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this⟩
    let r : G →* RingAut L := MulSemiringAction.toRingAut G L.toSubfield
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Q →* RingAut L, ∀ x, ρ (q x) = r x :=
      ⟨q.liftOfSurjective onto ⟨r, fun x hx => RingEquiv.ext fun y => Subtype.ext (y.2 ⟨x, hx⟩)⟩,
        fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩
    let a := MulSemiringAction.compHom L ρ
    exact ⟨L, inferInstance, inferInstance, a, L.val, ⟨fun x y => congrArg Subtype.val (RingEquiv.congr_fun (hρ x) y),
      fun y hy => ⟨⟨y, fun x => hy x x.2⟩, rfl⟩⟩, (trdeg_eq (invariants k F q.ker)).trans trdeg⟩
  have : SMulCommClass Q k E := ⟨onto.forall.2 fun x c y => φ.injective <| show φ _ = φ _ by
    rw [h.map_smul, map_smul, map_smul, h.map_smul, smul_comm]⟩
  refine ⟨⟨E, fun y => ?_, trdeg, ?_, fun V top hk => onto.forall.2 fun _ => h.unramified isOpen ker ⟨V, top, hk⟩,
    h.exists_root isOpen ker root⟩, φ, h⟩
  · rw [← (continuous.isClosedMap.isQuotientMap continuous onto).isOpen_preimage]
    convert isOpen (φ y) using 1
    exact Set.ext fun _ => h.smul_eq_iff
  have : invariants k E Q = (invariants k F G).comap φ :=
    SetLike.ext fun y => (onto.forall (p := (· • y = y))).trans (forall_congr' fun _ => h.smul_eq_iff)
  have e : invariants k E Q ≃ₐ[k] invariants k F G := (IntermediateField.equivMap _ φ).trans <|
    IntermediateField.equivOfEq <| this ▸ IntermediateField.map_comap_eq_self fun y hy => h.exists_eq y fun x _ => hy x
  exact IntermediateField.essFiniteType_iff.1 <| (Algebra.EssFiniteType.iff_of_algEquiv e).2
    ((isFunctionField_iff k _).1 inferInstance).1

end CuspFilling₂

theorem CuspFilling₂.exists_deck {p : ℕ} {k F Q : Type} [Field k] [Field F] [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] (Z : UniversalCover p k Q) (φ ψ : Z.E →+* F) (h : ∀ y ∈ Z.F, ψ y = φ y) :
    ∃ γ : Q, ∀ y, φ (γ • y) = ψ y := by
  let _ := φ.toAlgebra
  let f : Z.E →ₐ[Z.F] F := ⟨ψ, fun y => h y y.2⟩
  obtain ⟨γ, hγ⟩ := Z.exists_smul_eq (f.restrictNormal' Z.E).toRingEquiv fun y hy => (f.restrictNormal' Z.E).commutes ⟨y, hy⟩
  exact ⟨γ, fun y => (congrArg φ (hγ y)).trans (f.restrictNormal_commutes Z.E y)⟩

variable {p : ℕ} [Fact p.Prime] {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] {z : J → D}

namespace PuncturedCurve
variable (C : PuncturedCurve p z) (U : OpenNormalSubgroup D)

omit [TotallyDisconnectedSpace D] in
theorem isFunctionField_level :
    IsFunctionField (PadicAlgCl p) (FixedPoints.intermediateField U.toSubgroup : IntermediateField (PadicAlgCl p) C.F) :=
  CuspFilling₂.isFunctionField C.isOpen_stabilizer C.trdeg C.fg U.toOpenSubgroup

section
variable {U} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
  (Y : Curve p (PadicAlgCl p) Q) (φ : Y.E →ₐ[PadicAlgCl p] C.F) {N : Set Q} (hN : N ∈ 𝓝 1)
include hN

omit [CompactSpace D] [TotallyDisconnectedSpace D] in
theorem eventually_lift_embed : ∀ᶠ e in 𝓝 1, ∃ γ ∈ N, ∀ y, φ (γ • Y.lift (C.proj e).toRingEquiv y) = C.lift e (φ y) := by
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hN)
  obtain ⟨y₀, hy₀⟩ := Y.exists_stabilizer_eq M.toOpenSubgroup
  obtain ⟨s, hs⟩ := Y.fg_level_top
  have small : Tendsto (fun e => (C.proj e).toRingEquiv) (𝓝 1) (globalGalois _) :=
    C.map_eq_localGalois.trans_le localGalois_le_globalGalois
  have fixed (y : Y.E) : ∀ᶠ e in 𝓝 1, C.lift e (φ ((Y.lift (C.proj e).toRingEquiv).symm y)) = φ y := by
    filter_upwards [small.eventually (Y.eventually_lift_eq y), C.eventually_lift_eq (φ y)] with e h h'
    rw [(RingEquiv.symm_apply_eq _).2 h.symm, h']
  filter_upwards [small.eventually Y.eventually_mem_galois, fixed y₀, (eventually_all_finset s).2 fun y _ => fixed y]
    with e mem h₀ h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Y.E →+* C.F, ∀ y, C.lift e (φ ((Y.lift (C.proj e).toRingEquiv).symm y)) = ψ y :=
    ⟨(C.lift e).toRingHom.comp (φ.toRingHom.comp (Y.lift _).symm.toRingHom), fun _ => rfl⟩
  have lift (y) : ψ (Y.lift (C.proj e).toRingEquiv y) = C.lift e (φ y) := by rw [← hψ, RingEquiv.symm_apply_apply]
  simp only [hψ] at h₀ h
  obtain ⟨γ, hγ⟩ := CuspFilling₂.exists_deck Y.toUniversalCover φ.toRingHom ψ fun y hy => by
    refine RingHom.eqOn_field_closure ?_ (hs.ge hy)
    rintro y (⟨c, rfl⟩ | hy)
    · obtain ⟨c, rfl⟩ := (C.proj e).surjective c
      have := lift (algebraMap _ _ c)
      rwa [Y.lift_algebraMap _ mem, φ.commutes, C.lift_algebraMap, ← φ.commutes] at this
    · exact h y hy
  exact ⟨γ, interior_subset (hM ((hy₀ γ).1 (φ.injective ((hγ y₀).trans h₀)))), fun y => (hγ _).trans (lift y)⟩

theorem eventually_conj_aut {q : U.toSubgroup →* Q} (h : ∀ x y, φ (q x • y) = x.1 • φ y) :
    ∀ᶠ e in 𝓝 1, ∃ γ ∈ N, ∀ x, q (C.levelAut U e x) = γ * Y.aut (C.proj e).toRingEquiv (q x) * γ⁻¹ := by
  filter_upwards [C.eventually_lift_embed Y φ hN, C.eventually_coe_levelAut U] with e ⟨γ, mem, hγ⟩ coe
  refine ⟨γ, mem, fun x => eq_mul_inv_of_mul_eq <| eq_of_smul_eq_smul (α := Y.E) <|
    (Y.lift (C.proj e).toRingEquiv).surjective.forall.2 fun y => φ.injective <| show φ _ = φ _ from ?_⟩
  rw [mul_smul, mul_smul, ← Y.lift_smul, h, hγ, hγ, h, coe, C.lift_smul]

end

theorem nonempty_filling (hD : IsProPGroup p D) : Nonempty (C.Filling U) := by
  let K := Subgroup.closure {x : U.toSubgroup | x.1 ∈ cuspidal z}
  obtain ⟨Q, _, _, _, _, _, q, continuous, onto, ker⟩ : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q)
      (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q) (q : U.toSubgroup →* Q),
      Continuous q ∧ Surjective q ∧ q.ker = K.topologicalClosure := by
    have : K.Normal := ⟨fun _ hx γ => (K.comap (MulAut.conj γ).toMonoidHom).closure_le.2
      (fun x h => Subgroup.subset_closure (conj_mem_cuspidal γ.1 h)) hx⟩
    have := K.is_normal_topologicalClosure
    exact ⟨_ ⧸ K.topologicalClosure, inferInstance, inferInstance, inferInstance, inferInstance,
      Forms.HyperbolicCurveLGroup.totallyDisconnected_quotient _ isClosed_closure, QuotientGroup.mk' _, continuous_quot_mk,
      QuotientGroup.mk_surjective, QuotientGroup.ker_mk' _⟩
  have := C.isFunctionField_level U
  have inertia : K.topologicalClosure = CuspFilling₂.inertia (PadicAlgCl p) C.F U.toSubgroup :=
    congrArg (fun S => (Subgroup.closure S).topologicalClosure) <| Set.ext fun x => (C.mem_cuspidal x.1).trans
      ⟨fun ⟨V, top, hk, h⟩ => ⟨⟨V, top, hk⟩, h⟩, fun ⟨w, h⟩ => ⟨w.ring, w.ne_top, w.algebraMap_mem, h⟩⟩
  obtain ⟨Z, φ, h⟩ := CuspFilling₂.exists_cover (p := p) (G := U.toSubgroup) (F := C.F)
    (fun y => (C.isOpen_stabilizer y).preimage continuous_subtype_val)
    (ker.trans inertia) (fun f h => C.exists_root f fun V top hk => h ⟨V, top, hk⟩) C.trdeg continuous onto
  obtain ⟨Y, rfl⟩ := spreadsOut p _ Q Z ((Levels.isProPGroup_subgroup hD _).of_surjective ⟨q, continuous⟩ onto)
  exact ⟨⟨Q, q, continuous, onto, ker, Y, φ, h.1, h.2, fun _ hN => C.eventually_conj_aut Y φ hN h.1⟩⟩

end PuncturedCurve

variable (p) in
theorem deep_level_has_completion_of_genus_ge_two [RiemannExistence] : LevelsHaveFillings p := by
  intro D J _ _ _ _ _ z C hD
  filter_upwards [hD.eventually_two_le] with U hU
  obtain ⟨A⟩ := C.nonempty_filling U hD.1
  have := A.Y.isProSurfaceGroup ((Levels.isProPGroup_subgroup hD.1 _).of_surjective ⟨A.q, A.continuous⟩ A.surjective)
  exact ⟨A, _, hU _ _ A.q A.continuous A.surjective A.ker.le this, this⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
