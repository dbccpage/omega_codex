import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceFields
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.CurvePlace
open Polynomial IntermediateField
open scoped Pointwise

structure DescentDatum (k κ M Ω E : Type) [Field k] [Field κ] [Field M] [Field Ω] [Algebra k κ]
    [Algebra κ M] [Algebra M Ω] [Algebra κ Ω] [Algebra k Ω] [Group E] [TopologicalSpace E] where
  fg : (⊤ : IntermediateField κ M).FG
  trdeg : Algebra.trdeg κ Ω = 1
  N : IntermediateField M Ω
  act : E →* RingAut N
  injective : Function.Injective act
  isOpen : ∀ z, IsOpen {e | act e z = z}
  exists_act : ∀ T : RingAut N, (∀ z, (∀ e, act e z = z) → T z = z) → ∃ e, act e = T
  proj : E → κ ≃ₐ[k] κ
  surjective : Function.Surjective proj
  act_constant : ∀ e c (z : N), (z : Ω) = algebraMap κ Ω c →
    (act e z : Ω) = algebraMap κ Ω (proj e c)
  restrict : (Ω ≃ₐ[M] Ω) → E
  act_restrict : ∀ γ z, (act (restrict γ) z : Ω) = γ z
  exists_restrict : ∀ e, (∀ c, proj e c = c) → ∃ γ, restrict γ = e

namespace DescentDatum
variable {k κ M Ω E : Type} [Field k] [Field κ] [Field M] [Field Ω] [Algebra k κ] [Algebra κ M]
  [Algebra M Ω] [Algebra κ Ω] [Algebra k Ω] [Group E] [TopologicalSpace E] [IsScalarTower k κ Ω]
  [IsScalarTower κ M Ω] (D : DescentDatum k κ M Ω E)

def field : IntermediateField k Ω where
  carrier := {x | ∃ z : D.N, (∀ e, D.act e z = z) ∧ z = x}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, fun e => by rw [map_mul, hx, hy], rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, fun e => by rw [map_add, hx, hy], rfl⟩
  algebraMap_mem' c := ⟨algebraMap κ _ (algebraMap k κ c),
    fun e => Subtype.ext ((D.act_constant e (algebraMap k κ c) _ rfl).trans
      (congrArg (algebraMap κ Ω) ((D.proj e).commutes c))),
    (IsScalarTower.algebraMap_apply k κ Ω c).symm⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, fun e => by rw [map_inv₀, hx], rfl⟩

def inclusion : (Ω ≃ₐ[M] Ω) →* Ω ≃ₐ[D.field] Ω where
  toFun γ := .ofRingEquiv (f := γ.toRingEquiv) <| by
    rintro ⟨_, z, hz, rfl⟩
    exact (D.act_restrict γ z).symm.trans (congrArg Subtype.val (hz _))
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsTopologicalGroup E] [CompactSpace E]

theorem exists_polynomial (z : D.N) :
    ∃ P : D.field[X], P ≠ 0 ∧ aeval (z : Ω) P = 0 ∧ ∀ y : Ω, aeval y P = 0 → y ∈ D.N := by
  let _ : MulSemiringAction E D.N := .compHom _ D.act
  have := (MulAction.stabilizer E z).quotient_finite_of_isOpen (D.isOpen z)
  have := Fintype.ofFinite (E ⧸ MulAction.stabilizer E z)
  let Q : D.N[X] := ∏ q, (X - C (MulAction.ofQuotientStabilizer E z q))
  have hQ (e : E) : e • Q = Q := by
    refine (Finset.smul_prod' ..).trans (Fintype.prod_bijective _ (MulAction.bijective e) _ _ ?_)
    intro q
    rw [MulAction.ofQuotientStabilizer_smul, smul_sub, smul_X, smul_C]
  obtain ⟨P, hP⟩ := (mem_lifts _).1 <| (lifts_iff_coeff_lifts (f := algebraMap D.field Ω)
    (Q.map (algebraMap D.N Ω))).2 fun n =>
      ⟨⟨_, Q.coeff n, fun e => (coeff_smul e Q n).symm.trans (by rw [hQ]), rfl⟩,
        (Q.coeff_map (algebraMap D.N Ω) n).symm⟩
  have h (y : Ω) : aeval y P = 0 ↔ ∃ q, y = MulAction.ofQuotientStabilizer E z q := by
    rw [← eval_map_algebraMap, hP]
    simp [Q, Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ⟨P, ?_, (h _).2 ⟨(1 : E), congrArg Subtype.val (one_smul E z).symm⟩, fun y hy => ?_⟩
  · rintro rfl
    exact ((monic_prod_X_sub_C _ _).map _).ne_zero (hP.symm.trans (Polynomial.map_zero _))
  · obtain ⟨q, rfl⟩ := (h y).1 hy
    exact Subtype.prop _

theorem apply_mem (s : Ω ≃ₐ[D.field] Ω) (z : D.N) : s z ∈ D.N := by
  obtain ⟨P, -, h0, h⟩ := D.exists_polynomial z
  exact h _ (by rw [aeval_algHom_apply, h0, map_zero])

theorem exists_act_eq (s : Ω ≃ₐ[D.field] Ω) : ∃ e, ∀ z, (D.act e z : Ω) = s z := by
  let T : RingAut D.N :=
    { toFun z := ⟨s z, D.apply_mem s z⟩
      invFun z := ⟨s.symm z, D.apply_mem s.symm z⟩
      left_inv _ := Subtype.ext (s.symm_apply_apply _)
      right_inv _ := Subtype.ext (s.apply_symm_apply _)
      map_mul' _ _ := Subtype.ext (map_mul s _ _)
      map_add' _ _ := Subtype.ext (map_add s _ _) }
  obtain ⟨e, he⟩ := D.exists_act T fun z hz => Subtype.ext (s.commutes ⟨z, z, hz, rfl⟩)
  exact ⟨e, fun z => by rw [he]; rfl⟩

def hom : (Ω ≃ₐ[D.field] Ω) →* E :=
  .mk' (fun s => (D.exists_act_eq s).choose) fun s t => D.injective <| by
    ext z
    rw [(D.exists_act_eq (s * t)).choose_spec, map_mul, RingAut.mul_apply,
      (D.exists_act_eq s).choose_spec, (D.exists_act_eq t).choose_spec, AlgEquiv.mul_apply]

theorem act_hom (s : Ω ≃ₐ[D.field] Ω) (z : D.N) : (D.act (D.hom s) z : Ω) = s z :=
  (D.exists_act_eq s).choose_spec z

theorem hom_inclusion (γ : Ω ≃ₐ[M] Ω) : D.hom (D.inclusion γ) = D.restrict γ :=
  D.injective <| RingEquiv.ext fun z => Subtype.ext <| (D.act_hom _ z).trans (D.act_restrict γ z).symm

theorem proj_hom (s : Ω ≃ₐ[D.field] Ω) (c : κ) :
    algebraMap κ Ω (D.proj (D.hom s) c) = s (algebraMap κ Ω c) :=
  (D.act_constant _ c (algebraMap κ _ c) rfl).symm.trans (D.act_hom s _)

theorem apply_algebraMap (s : Ω ≃ₐ[D.field] Ω) (hs : ∀ c, s (algebraMap κ Ω c) = algebraMap κ Ω c)
    (m : M) : s (algebraMap M Ω m) = algebraMap M Ω m := by
  obtain ⟨γ, hγ⟩ := D.exists_restrict (D.hom s) fun c =>
    (algebraMap κ Ω).injective ((D.proj_hom s c).trans (hs c))
  refine (D.act_hom s (algebraMap M _ m)).symm.trans ?_
  rw [← hγ, D.act_restrict]
  exact γ.commutes m

variable [Algebra.IsAlgebraic M Ω]

instance isAlgebraic : Algebra.IsAlgebraic D.field Ω :=
  isAlgebraic_of_range M fun m =>
    let ⟨P, h, h0, _⟩ := D.exists_polynomial (algebraMap M _ m); ⟨P, h, h0⟩

theorem continuous_hom : Continuous D.hom := by
  refine continuous_of_isOpen_preimage _
    (fun z : D.N => (MulAction.stabilizer (RingAut D.N) z).comap D.act) D.isOpen
    (fun e h => D.injective (by rw [map_one]; exact RingEquiv.ext h)) fun z => ?_
  convert stabilizer_isOpen_of_isIntegral (K := D.field) (z : Ω) using 1
  ext s
  change D.act (D.hom s) z = z ↔ s z = z
  rw [Subtype.ext_iff, act_hom]

theorem trdeg_field [Algebra.IsAlgebraic k κ] : Algebra.trdeg k D.field = 1 := by
  have h := (trdeg_add_eq k D.field (A := Ω)).trans (trdeg_add_eq k κ (A := Ω)).symm
  rwa [trdeg_eq_zero (R := D.field), trdeg_eq_zero (R := k) (A := κ), add_zero, zero_add,
    D.trdeg] at h

variable [CharZero k] [IsAlgClosed Ω]

theorem exists_generators :
    ∃ S : Finset Ω, (S : Set Ω) ⊆ D.field ∧ ∀ m, algebraMap M Ω m ∈ adjoin κ (S : Set Ω) := by
  classical
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  let L := adjoin κ (D.field : Set Ω)
  have : Algebra.IsAlgebraic L Ω := isAlgebraic_of_range D.field fun x =>
    isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ x.2⟩ : L)
  have h (m) : algebraMap M Ω m ∈ L := by
    obtain ⟨y, hy⟩ := mem_range_of_fixed L (x := algebraMap M Ω m) fun s => D.apply_algebraMap
      (.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, subset_adjoin _ _ x.2⟩)
      (fun c => s.commutes (algebraMap κ L c)) m
    exact hy ▸ y.2
  choose S hS hm using fun m => exists_finset_of_mem_adjoin (h m)
  obtain ⟨T, hT⟩ := D.fg
  refine ⟨T.biUnion S, by simpa using fun m _ => hS m, fun m => ?_⟩
  have hle : adjoin κ (T : Set M) ≤
      (adjoin κ (T.biUnion S : Set Ω)).comap (IsScalarTower.toAlgHom κ M Ω) :=
    adjoin_le_iff.2 fun t ht =>
      adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S ht)) (hm t)
  exact hle (hT.ge mem_top)

variable [IsAlgClosed κ] [Algebra.IsAlgebraic k κ]

theorem fg_field : D.field.FG := by
  have : CharZero M :=
    charZero_of_injective_ringHom ((algebraMap κ M).comp (algebraMap k κ)).injective
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  obtain ⟨S, hS, hM⟩ := D.exists_generators
  refine ⟨S, le_antisymm (adjoin_le_iff.2 hS) fun x hx => ?_⟩
  let L := adjoin k (S : Set Ω)
  have hgen (A : Subfield Ω) (h1 : ∀ c, algebraMap κ Ω c ∈ A) (h2 : (S : Set Ω) ⊆ A) (m) :
      algebraMap M Ω m ∈ A :=
    Subfield.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 h1) h2) (hM m)
  have : Algebra.IsAlgebraic L Ω := isAlgebraic_of_range M fun m => mem_algebraicClosure_iff.1 <|
    hgen (algebraicClosure L Ω).toSubfield
      (fun c => mem_algebraicClosure_iff.2
        (((isAlgebraic_iff_mem_range k κ).2 ⟨c, rfl⟩).tower_top L))
      (fun y hy => (algebraicClosure L Ω).algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) m
  obtain ⟨m, hm⟩ := mem_range_of_fixed M (x := x) fun γ => (D.inclusion γ).commutes ⟨x, hx⟩
  suffices h : ∀ s : Ω ≃ₐ[L] Ω, s x = x by
    obtain ⟨y, hy⟩ := mem_range_of_fixed L h
    exact hy ▸ y.2
  intro s
  obtain ⟨e, he⟩ := D.surjective ((s.restrictScalars k).restrictNormal κ)
  let i := algebraMap D.N Ω
  obtain ⟨z, hz, hzm⟩ := hgen (((i.comp (D.act e).toRingHom).eqLocusField
    (s.toRingEquiv.toRingHom.comp i)).map i)
    (fun c => ⟨algebraMap κ _ c, (D.act_constant e c _ rfl).trans <| by
      rw [he, AlgEquiv.restrictNormal_commutes]; rfl, rfl⟩)
    (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hS hy
      exact ⟨z, (congrArg i (hz e)).trans (s.commutes ⟨z, subset_adjoin _ _ hy⟩).symm, rfl⟩) m
  obtain ⟨z', hz', rfl⟩ := hx
  obtain rfl : z = z' := Subtype.ext (hzm.trans hm)
  exact (Eq.symm hz).trans (congrArg i (hz' e))

abbrev curve : FieldCurve k where
  Ω := Ω
  F := D.field
  fg := D.fg_field
  trdeg := D.trdeg_field
  constants := by
    refine bot_unique fun x hx => ?_
    obtain ⟨c, hc⟩ := (isAlgebraic_iff_mem_range k κ).1
      ((mem_algebraicClosure_iff.1 hx).algebraMap (A := Ω))
    obtain ⟨z, hz, hzx⟩ := x.2
    obtain ⟨b, rfl⟩ := mem_range_of_fixed k (x := c) fun σ => by
      obtain ⟨e, rfl⟩ := D.surjective σ
      refine (algebraMap κ Ω).injective ?_
      rw [← D.act_constant e c z (hzx.trans hc.symm), hz]
      exact hzx.trans hc.symm
    exact mem_bot.2 ⟨b, Subtype.ext ((IsScalarTower.algebraMap_apply k κ Ω b).trans hc)⟩
  algebraic := inferInstance
  cusps := ∅
  finite := Set.finite_empty

theorem mem_geometric (s : Ω ≃ₐ[D.field] Ω) : s ∈ D.curve.geometric ↔ ∃ γ, D.inclusion γ = s := by
  rw [D.curve.mem_geometric]
  refine ⟨fun h => ⟨.ofRingEquiv (f := s.toRingEquiv) (D.apply_algebraMap s fun c =>
    h _ ((isAlgebraic_iff_mem_range k κ).2 ⟨c, rfl⟩)), rfl⟩, ?_⟩
  rintro ⟨γ, rfl⟩ x hx
  obtain ⟨c, rfl⟩ := (isAlgebraic_iff_mem_range k κ).1 hx
  exact (γ.restrictScalars κ).commutes c

theorem mem_places (V : ValuationSubring Ω) :
    V ∈ D.curve.places ↔ V ≠ ⊤ ∧ ∀ c, algebraMap κ Ω c ∈ V := by
  simp [FieldCurve.places, isAlgebraic_iff_mem_range k κ (Ω := Ω)]

theorem ker_hom [T2Space E] (h : ∀ γ, D.restrict γ = 1 ↔ ∀ U : Subgroup (Ω ≃ₐ[M] Ω), U.Normal →
    IsOpen (U : Set (Ω ≃ₐ[M] Ω)) → (∀ V : ValuationSubring Ω, V ≠ ⊤ → (∀ c, algebraMap κ Ω c ∈ V) →
      ∀ δ : Ω ≃ₐ[M] Ω, (∀ z, z ∈ V ↔ δ z ∈ V) → δ ∈ U) → γ ∈ U) :
    D.hom.ker = D.curve.kernel := by
  have : IsAlgClosure D.field Ω := ⟨inferInstance, inferInstance⟩
  refine le_antisymm (fun s hs => ?_) (Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 ?_) (isClosed_singleton.preimage D.continuous_hom))
  · rw [MonoidHom.mem_ker] at hs
    obtain ⟨γ, rfl⟩ : ∃ γ, D.inclusion γ = s := ⟨.ofRingEquiv (f := s.toRingEquiv) fun m =>
      (D.act_hom s (algebraMap M _ m)).symm.trans (by rw [hs, map_one]; rfl), rfl⟩
    have hc : Continuous D.inclusion := continuous_of_isOpen_preimage _
      (fun z : Ω => MulAction.stabilizer _ z) stabilizer_isOpen_of_isIntegral
      (fun _ h => AlgEquiv.ext h) (stabilizer_isOpen_of_isIntegral (K := M))
    have := D.curve.normal_kernel
    refine mem_of_forall_open_normal D.curve.kernel (Subgroup.isClosed_topologicalClosure _)
      fun U hn ho hU => ?_
    refine (h γ).1 (D.hom_inclusion γ ▸ hs) (U.comap D.inclusion) (hn.comap _) (ho.preimage hc)
      fun V hV hκ δ hδ => hU (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ?_))
    exact ⟨V, (D.mem_places V).2 ⟨hV, hκ⟩, id,
      fun x => valuation_sub_lt_one D.trdeg hV hκ (δ.restrictScalars κ) hδ⟩
  · rintro s ⟨V, hV, -, hs⟩
    obtain ⟨γ, rfl⟩ := (D.mem_geometric s).1 (D.curve.inertia_subset_geometric hV hs)
    rw [D.mem_places] at hV
    refine (D.hom_inclusion γ).trans ((h γ).2 fun U _ _ hU => hU V hV.1 hV.2 γ fun z => ?_)
    have e := ValuationSubring.smul_mem_pointwise_smul_iff (g := D.inclusion γ) (S := V) (x := z)
    rw [D.curve.smul_eq_of_mem_inertia hs] at e
    exact e.symm

end DescentDatum
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.CurvePlace
