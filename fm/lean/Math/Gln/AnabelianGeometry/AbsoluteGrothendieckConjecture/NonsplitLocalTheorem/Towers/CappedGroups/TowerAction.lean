import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A)

theorem action_eq_act_of_inl_mem {d : X.F} (h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := by
  simp only [Pre0.a, dif_pos h]

theorem action_mul_of_mem {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : CrossedProductTowers.GroupCrossedProduct.inl (d * d') ∈ T.E := T.D.mul_mem hd hd'
  rw [action_eq_act_of_inl_mem T h, action_eq_act_of_inl_mem T hd, action_eq_act_of_inl_mem T hd']
  have e : (⟨_, h⟩ : T.E) = ⟨_, hd⟩ * ⟨_, hd'⟩ := Subtype.ext (map_mul _ _ _)
  rw [e, map_mul]
  rfl

theorem action_one_eq_self (z : T.KK) : T.a 1 z = z := by
  have h : CrossedProductTowers.GroupCrossedProduct.inl (1 : X.F) ∈ T.E := T.D.one_mem
  rw [action_eq_act_of_inl_mem T h]
  have e : (⟨_, h⟩ : T.E) = 1 := Subtype.ext (map_one _)
  rw [e, map_one]
  rfl

theorem action_algebraMap_ratFunc {d : X.F} (hd : d ∈ T.D) (r : RatFunc (Qb p)) :
    T.a d (algebraMap (RatFunc (Qb p)) T.KK r) = algebraMap (RatFunc (Qb p)) T.KK r := by
  rw [action_eq_act_of_inl_mem T hd]
  exact T.fixX ⟨_, hd⟩ (CrossedProductTowers.GroupCrossedProduct.right_inl d) r

theorem action_algebraMap_constant {d : X.F} (hd : d ∈ T.D) (s : Qb p) :
    T.a d (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
  exact action_algebraMap_ratFunc T hd _

theorem eq_of_action_eq {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) : d = d' := by
  have e : T.act ⟨_, hd⟩ = T.act ⟨_, hd'⟩ := by
    ext z
    rw [← action_eq_act_of_inl_mem T hd, ← action_eq_act_of_inl_mem T hd', h]
  have := congrArg Subtype.val (T.faith e)
  exact CrossedProductTowers.GroupCrossedProduct.inl_injective this

def actionRingEquiv {d : X.F} (hd : d ∈ T.D) : T.KK ≃+* T.KK := T.act ⟨_, hd⟩

theorem actionRingEquiv_apply {d : X.F} (hd : d ∈ T.D) (z : T.KK) : actionRingEquiv T hd z = T.a d z := (action_eq_act_of_inl_mem T hd z).symm

theorem exists_open_subgroup_fixing₄ (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ T.D ⊓ N, T.a d z = z := by
  obtain ⟨N, U, hN, -, h⟩ := T.cont z
  refine ⟨N, hN, fun d hd => ?_⟩
  rw [action_eq_act_of_inl_mem T hd.1]
  refine h ⟨_, hd.1⟩ ?_ ?_
  · simpa using hd.2
  · simp only [CrossedProductTowers.GroupCrossedProduct.right_inl, OneMemClass.coe_one]
    exact U.one_mem

theorem fixedField_antitone₄ {V V' : Subgroup X.F} (h : V' ≤ V) {z : T.KK} (hz : z ∈ T.M V) : z ∈ T.M V' :=
  fun d hd => hz d ⟨hd.1, h hd.2⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

def infInclusionHom : ↥(T.D ⊓ V) →* T.E where
  toFun d := ⟨CrossedProductTowers.GroupCrossedProduct.inl d.1, d.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' d d' := Subtype.ext (map_mul _ _ _)

def infRingAutHom : ↥(T.D ⊓ V) →* RingAut T.KK := T.act.comp (infInclusionHom T V)

theorem infRingAutHom_apply (d : ↥(T.D ⊓ V)) (z : T.KK) : infRingAutHom T V d z = T.a d z :=
  (action_eq_act_of_inl_mem T d.2.1 z).symm

theorem finite_orbit_infRingAutHom (z : T.KK) : (Set.range fun d : ↥(T.D ⊓ V) => infRingAutHom T V d z).Finite := by
  classical
  obtain ⟨N, hN, hz⟩ := exists_open_subgroup_fixing₄ T z
  have : Finite (X.F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun q : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V) =>
    infRingAutHom T V (Quotient.out q) z)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(d : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (T.D ⊓ V)) d
  show infRingAutHom T V (Quotient.out (QuotientGroup.mk d)) z = _
  rw [hh, map_mul, RingAut.mul_apply]
  congr 1
  rw [infRingAutHom_apply]
  exact hz _ ⟨(h : ↥(T.D ⊓ V)).2.1, Subgroup.mem_subgroupOf.mp h.2⟩

theorem mem_range_algebraMap_of_fixed (z : T.KK) (h : ∀ d : ↥(T.D ⊓ V), infRingAutHom T V d z = z) :
    z ∈ Set.range (algebraMap (T.M V) T.KK) :=
  ⟨⟨z, fun d hd => by rw [← infRingAutHom_apply T V ⟨d, hd⟩]; exact h _⟩, rfl⟩

instance instCharZeroTowerField : CharZero T.KK :=
  charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective

theorem normal_over_fixedField₂ : Normal (T.M V) T.KK := normal_of_finite_orbits_of_fixed_mem_range (infRingAutHom T V) (finite_orbit_infRingAutHom T V) (mem_range_algebraMap_of_fixed T V)

theorem isGalois_over_fixedField₂ : IsGalois (T.M V) T.KK := by
  have hn := normal_over_fixedField₂ T V
  have : CharZero (T.M V) := charZero_of_injective_algebraMap (algebraMap (RatFunc (Qb p)) (T.M V)).injective
  exact IsGalois.mk

def infToGaloisGroup : ↥(T.D ⊓ V) →* (T.KK ≃ₐ[T.M V] T.KK) where
  toFun d := AlgEquiv.ofRingEquiv (f := infRingAutHom T V d) (fun x => by
    rw [infRingAutHom_apply]; exact x.2 d.1 d.2)
  map_one' := by ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_one, AlgEquiv.one_apply]; rfl
  map_mul' d d' := by
    ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_mul, AlgEquiv.mul_apply]; rfl

theorem infToGaloisGroup_apply (d : ↥(T.D ⊓ V)) (z : T.KK) : infToGaloisGroup T V d z = T.a d z :=
  infRingAutHom_apply T V d z

theorem infToGaloisGroup_injective : Function.Injective (infToGaloisGroup T V) := by
  intro d d' h
  apply Subtype.ext
  refine eq_of_action_eq T d.2.1 d'.2.1 fun z => ?_
  rw [← infToGaloisGroup_apply, ← infToGaloisGroup_apply, h]

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

theorem ga_closedInf (hV : IsOpen (V : Set X.F)) : IsClosed ((T.D ⊓ V : Subgroup X.F) : Set X.F) := by
  rw [Subgroup.coe_inf]
  exact T.D_closed.inter (V.isClosed_of_isOpen hV)

theorem compactSpace_inf_of_isOpen₅ (hV : IsOpen (V : Set X.F)) : CompactSpace ↥(T.D ⊓ V) :=
  isCompact_iff_compactSpace.mp (ga_closedInf T V hV).isCompact

theorem ga_fixOpenSubgroup {n : ℕ} (s : Fin n → T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ d ∈ T.D ⊓ N, ∀ i, T.a d (s i) = s i := by
  choose N hN hfix using fun i => exists_open_subgroup_fixing₄ T (s i)
  refine ⟨⨅ i, N i, ?_, fun d hd i => hfix i d ⟨hd.1, iInf_le N i hd.2⟩⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hN

theorem continuous_infToGaloisGroup : Continuous (infToGaloisGroup T V) := by
  apply continuous_of_continuousAt_one (infToGaloisGroup T V)
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).mp hU
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := T.M V) (M := E)
  obtain ⟨N, hN, hfix⟩ := ga_fixOpenSubgroup T (fun i => ((s i : E) : T.KK))
  have hO : IsOpen {d : ↥(T.D ⊓ V) | (d : X.F) ∈ N} := hN.preimage continuous_subtype_val
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hO.mem_nhds N.one_mem) fun d hd => hEU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have e : ((infToGaloisGroup T V d).toLinearMap.comp E.val.toLinearMap : E →ₗ[T.M V] T.KK) = E.val.toLinearMap := by
    refine LinearMap.ext_on_range hs fun i => ?_
    show infToGaloisGroup T V d ((s i : E) : T.KK) = ((s i : E) : T.KK)
    rw [infToGaloisGroup_apply]
    exact hfix d ⟨d.2.1, hd⟩ i
  exact congrArg (fun f => f (⟨x, hx⟩ : E)) e

theorem infToGaloisGroup_surjective (hV : IsOpen (V : Set X.F)) : Function.Surjective (infToGaloisGroup T V) := by
  have : IsGalois (T.M V) T.KK := isGalois_over_fixedField₂ T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_inf_of_isOpen₅ T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hc : IsClosed ((infToGaloisGroup T V).range : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range (continuous_infToGaloisGroup T V)).isClosed
  let H : ClosedSubgroup (T.KK ≃ₐ[T.M V] T.KK) := ⟨(infToGaloisGroup T V).range, hc⟩
  have hb : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [IntermediateField.mem_fixedField_iff] at hx
    rw [IntermediateField.mem_bot]
    refine mem_range_algebraMap_of_fixed T V x fun d => ?_
    rw [infRingAutHom_apply, ← infToGaloisGroup_apply]
    exact hx _ ⟨d, rfl⟩
  have h := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hb, IntermediateField.fixingSubgroup_bot] at h
  intro σ
  have hσ : σ ∈ H.toSubgroup := h ▸ Subgroup.mem_top σ
  obtain ⟨d, hd⟩ := hσ
  exact ⟨d, hd⟩

theorem existsUnique_algEquiv_eq_action (hV : IsOpen (V : Set X.F)) (γ : T.KK ≃ₐ[T.M V] T.KK) :
    ∃! d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ z = T.a d z := by
  obtain ⟨d, rfl⟩ := infToGaloisGroup_surjective T V hV γ
  refine ⟨d, ⟨d.2, fun z => infToGaloisGroup_apply T V d z⟩, fun d' ⟨hd', h⟩ => ?_⟩
  have := infToGaloisGroup_injective T V (a₁ := ⟨d', hd'⟩) (a₂ := d) (AlgEquiv.ext fun z => by
    rw [infToGaloisGroup_apply, infToGaloisGroup_apply, ← h, infToGaloisGroup_apply])
  exact congrArg Subtype.val this

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A)

def fixedIntermediateField₇ {V V' : Subgroup X.F} (h : V' ≤ V) : IntermediateField (T.M V) T.KK :=
  Subfield.toIntermediateField (T.M V').toSubfield fun x => fixedField_antitone₄ T h x.2

theorem infToGaloisGroup_mem_fixingSubgroup_iff {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) (d : ↥(T.D ⊓ V)) :
    infToGaloisGroup T V d ∈ (fixedIntermediateField₇ T h).fixingSubgroup ↔ (d : X.F) ∈ V' := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hf
    let γ : T.KK ≃ₐ[T.M V'] T.KK := AlgEquiv.ofRingEquiv (f := infRingAutHom T V d) (fun x => by
      show infRingAutHom T V d (x : T.KK) = x
      rw [infRingAutHom_apply, ← infToGaloisGroup_apply]; exact hf _ x.2)
    obtain ⟨d'', ⟨hd'', hγ⟩, -⟩ := existsUnique_algEquiv_eq_action T V' hV' γ
    have e : (d : X.F) = d'' := eq_of_action_eq T d.2.1 hd''.1 fun z => by
      rw [← hγ z]; exact (infRingAutHom_apply T V d z).symm
    rw [e]; exact hd''.2
  · intro hd x hx
    rw [infToGaloisGroup_apply]
    exact hx _ ⟨d.2.1, hd⟩

theorem fixingSubgroup_fixedIntermediateField₂ {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    (fixedIntermediateField₇ T h).fixingSubgroup = ((T.D ⊓ V').subgroupOf (T.D ⊓ V)).map (infToGaloisGroup T V) := by
  ext σ
  obtain ⟨d, rfl⟩ := infToGaloisGroup_surjective T V hV σ
  rw [infToGaloisGroup_mem_fixingSubgroup_iff T h hV', Subgroup.mem_map]
  constructor
  · intro hd
    exact ⟨d, Subgroup.mem_subgroupOf.mpr ⟨d.2.1, hd⟩, rfl⟩
  · rintro ⟨d', hd', e⟩
    rw [← infToGaloisGroup_injective T V e]
    exact (Subgroup.mem_subgroupOf.mp hd').2

theorem finrank_fixedIntermediateField {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    Module.finrank (T.M V) (fixedIntermediateField₇ T h) = (T.D ⊓ V').relIndex (T.D ⊓ V) := by
  have : IsGalois (T.M V) T.KK := isGalois_over_fixedField₂ T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedIntermediateField₂ T h hV hV',
    Subgroup.index_map_of_bijective ⟨infToGaloisGroup_injective T V, infToGaloisGroup_surjective T V hV⟩]
  rfl

theorem relIndex_inf_ne_zero₂ {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) :
    (T.D ⊓ V').relIndex (T.D ⊓ V) ≠ 0 := by
  have : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  have : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have e : (T.D ⊓ V').subgroupOf (T.D ⊓ V) = V'.subgroupOf (T.D ⊓ V) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.2, fun h' => ⟨x.2.1, h'⟩⟩
  rw [Subgroup.relIndex, e]
  exact Subgroup.FiniteIndex.index_ne_zero

def fixedIntermediateFieldEquiv₂ {V V' : Subgroup X.F} (h : V' ≤ V) : fixedIntermediateField₇ T h ≃ₗ[RatFunc (Qb p)] T.M V' where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A)

theorem finiteDimensional_fixedField_top₅ : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤) := by
  obtain ⟨B, hB⟩ := T.fin
  have hle : Subalgebra.toSubmodule (T.M ⊤).toSubalgebra ≤
      Submodule.span (RatFunc (Qb p)) (B : Set T.KK) := by
    intro z hz
    refine hB z fun e he => ?_
    have ee : (e : GroupCrossedProduct A) = CrossedProductTowers.GroupCrossedProduct.inl (e : GroupCrossedProduct A).left :=
      CrossedProductTowers.GroupCrossedProduct.ext rfl (by rw [he, CrossedProductTowers.GroupCrossedProduct.right_inl])
    have hd : CrossedProductTowers.GroupCrossedProduct.inl (e : GroupCrossedProduct A).left ∈ T.E := ee ▸ e.2
    have h1 : T.a (e : GroupCrossedProduct A).left z = z := hz _ ⟨hd, Subgroup.mem_top _⟩
    rw [action_eq_act_of_inl_mem T hd] at h1
    have e2 : e = ⟨_, hd⟩ := Subtype.ext ee
    rw [e2]; exact h1
  have : FiniteDimensional (RatFunc (Qb p)) (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) :=
    Submodule.finiteDimensional_of_le hle
  let e : (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) ≃ₗ[RatFunc (Qb p)] T.M ⊤ :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

theorem finiteDimensional_fixedField₂ {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) : FiniteDimensional (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_fixedField_top₅ T
  have h : V ≤ ⊤ := le_top
  have hpos : 0 < Module.finrank (T.M ⊤) (fixedIntermediateField₇ T h) := by
    rw [finrank_fixedIntermediateField T h (isOpen_coe_top_subgroup) hV]; exact Nat.pos_of_ne_zero (relIndex_inf_ne_zero₂ T h hV)
  have : FiniteDimensional (T.M ⊤) (fixedIntermediateField₇ T h) := Module.finite_of_finrank_pos hpos
  have : Module.Finite (RatFunc (Qb p)) (fixedIntermediateField₇ T h) := Module.Finite.trans (T.M ⊤) (fixedIntermediateField₇ T h)
  exact Module.Finite.equiv (fixedIntermediateFieldEquiv₂ T h)

theorem finrank_fixedField_eq_relIndex_mul₇ {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F))
    (h : V' ≤ V) : Module.finrank (RatFunc (Qb p)) (T.M V') =
      (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_fixedField₂ T hV
  rw [← (fixedIntermediateFieldEquiv₂ T h).finrank_eq, ← Module.finrank_mul_finrank (RatFunc (Qb p)) (T.M V) (fixedIntermediateField₇ T h),
    finrank_fixedIntermediateField T h hV hV', mul_comm]

theorem exists_open_mem_fixedField₄ (z : T.KK) : ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V' := by
  obtain ⟨N, hN, hz⟩ := exists_open_subgroup_fixing₄ T z
  exact ⟨N, hN, hz⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

theorem proP_galoisGroup_fixedField₂ (hV : IsOpen (V : Set X.F)) : ProP p (T.KK ≃ₐ[T.M V] T.KK) := by
  intro N hN _
  have hU : IsOpen ((N.comap (infToGaloisGroup T V) : Subgroup ↥(T.D ⊓ V)) : Set ↥(T.D ⊓ V)) :=
    hN.preimage (continuous_infToGaloisGroup T V)
  rw [← Subgroup.index_comap_of_surjective N (infToGaloisGroup_surjective T V hV)]
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have h1 : (1 : X.F) ∈ W := by
    have : (1 : ↥(T.D ⊓ V)) ∈ Subtype.val ⁻¹' W := by
      rw [hWU]; exact (N.comap (infToGaloisGroup T V)).one_mem
    exact this
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  have hle : N'.toSubgroup.subgroupOf (T.D ⊓ V) ≤ N.comap (infToGaloisGroup T V) := by
    intro x hx
    have : x ∈ Subtype.val ⁻¹' W := hN' (Subgroup.mem_subgroupOf.mp hx)
    rw [hWU] at this; exact this
  obtain ⟨n, hn⟩ := (ga_proPGroup (p := p) (X := X)) N'.toSubgroup N'.isOpen' (inferInstance : (N'.toSubgroup).Normal)
  have hd : (N.comap (infToGaloisGroup T V)).index ∣ p ^ n := by
    refine (Subgroup.index_dvd_of_le hle).trans ?_
    rw [← hn]
    exact Subgroup.relIndex_dvd_index_of_normal (H := N'.toSubgroup) (K := T.D ⊓ V)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  exact ⟨m, hm⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

instance ga_tower : IsScalarTower (Qb p) (T.M V) T.KK :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem place_comap_fixedField_ne_top₇ (O : Place (Qb p) T.KK) : O.1.comap (algebraMap (T.M V) T.KK) ≠ ⊤ := by
  intro htop
  apply O.2.2
  rw [eq_top_iff]
  intro z _
  have hall : ∀ c : T.M V, algebraMap (T.M V) T.KK c ∈ O.1 := fun c => by
    have : c ∈ O.1.comap (algebraMap (T.M V) T.KK) := by rw [htop]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨P, hPm, hPz⟩ := (normal_over_fixedField₂ T V).isIntegral z
  have hl : P.map (algebraMap (T.M V) T.KK) ∈ lifts (O.1.subtype) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hall _⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hl (hPm.map _)
  have hint : IsIntegral O.1 z := by
    refine ⟨Q, hQm, ?_⟩
    rw [eval₂_eq_eval_map]
    have e : Q.map (algebraMap O.1 T.KK) = P.map (algebraMap (T.M V) T.KK) := hQ
    rw [e, ← eval₂_eq_eval_map]
    exact hPz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

def placeBelow₅ (O : Place (Qb p) T.KK) : Place (Qb p) (T.M V) :=
  ⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact O.2.1 c,
    place_comap_fixedField_ne_top₇ T V O⟩

theorem placeBelow_val (O : Place (Qb p) T.KK) : (placeBelow₅ T V O).1 = O.1.comap (algebraMap (T.M V) T.KK) := rfl

theorem parameter_of_isUnif_placeBelow (O : Place (Qb p) T.KK) {t : T.M V} (ht : IsUnif (placeBelow₅ T V O) t) : T.Par V O (t : T.KK) := by
  obtain ⟨h0, h1, h2⟩ := ht
  refine ⟨t.2, fun h => h0 (Subtype.ext h), (comap_valuation_lt_one_iff₆ _ O.1 t).mp h1, fun z hz hzv => ?_⟩
  have h3 := h2 ⟨z, hz⟩ ((comap_valuation_lt_one_iff₆ (algebraMap (T.M V) T.KK) O.1 ⟨z, hz⟩).mpr hzv)
  exact (comap_valuation_le_iff₅ (algebraMap (T.M V) T.KK) O.1 h0).mp h3

theorem exists_isUnif_and_parameter₃ (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ t : T.M V, IsUnif (placeBelow₅ T V O) t ∧ T.Par V O (t : T.KK) := by
  have := finiteDimensional_fixedField₂ T hV
  obtain ⟨t, ht⟩ := exists_isUnif_thm (placeBelow₅ T V O)
  exact ⟨t, ht, parameter_of_isUnif_placeBelow T V O ht⟩

theorem valuation_eq_of_parameter₄ {O : Place (Qb p) T.KK} {t t' : T.KK} (ht : T.Par V O t) (ht' : T.Par V O t') :
    O.1.valuation t = O.1.valuation t' :=
  le_antisymm (ht'.2.2.2 t ht.1 ht.2.2.1) (ht.2.2.2 t' ht'.1 ht'.2.2.1)

theorem same_trace_iff_exists_moves₃ (hV : IsOpen (V : Set X.F)) (O O' : Place (Qb p) T.KK) :
    (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.SendsPlaceTo d O O' := by
  constructor
  · intro h
    have : IsGalois (T.M V) T.KK := isGalois_over_fixedField₂ T V
    obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := T.M V) O.1 O'.1 fun x => h x x.2
    obtain ⟨d, rfl⟩ := infToGaloisGroup_surjective T V hV δ
    refine ⟨d, d.2.2, d.2.1, fun z => ?_⟩
    rw [hδ z, infToGaloisGroup_apply]
  · rintro ⟨d, hdV, hd, hm⟩ z hz
    rw [hm z, hz d ⟨hd, hdV⟩]

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
end
