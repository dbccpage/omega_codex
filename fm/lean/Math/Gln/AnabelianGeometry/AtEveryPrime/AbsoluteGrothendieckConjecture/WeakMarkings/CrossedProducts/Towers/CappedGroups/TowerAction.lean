import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.TowerAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem decomposition_act_eq_act_atEveryPrime {d : X.F} (h : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := by
  simp only [Pre0AtEveryPrime.a, dif_pos h]

theorem decomposition_act_mul_atEveryPrime {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (d * d') ∈ T.E := T.D.mul_mem hd hd'
  rw [decomposition_act_eq_act_atEveryPrime T h, decomposition_act_eq_act_atEveryPrime T hd, decomposition_act_eq_act_atEveryPrime T hd']
  have e : (⟨_, h⟩ : T.E) = ⟨_, hd⟩ * ⟨_, hd'⟩ := Subtype.ext (map_mul _ _ _)
  rw [e, map_mul]
  rfl

theorem decomposition_act_one_atEveryPrime (z : T.KK) : T.a 1 z = z := by
  have h : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (1 : X.F) ∈ T.E := T.D.one_mem
  rw [decomposition_act_eq_act_atEveryPrime T h]
  have e : (⟨_, h⟩ : T.E) = 1 := Subtype.ext (map_one _)
  rw [e, map_one]
  rfl

theorem decomposition_act_algebraMap_ratFunc_atEveryPrime {d : X.F} (hd : d ∈ T.D) (r : RatFunc (Qb p)) :
    T.a d (algebraMap (RatFunc (Qb p)) T.KK r) = algebraMap (RatFunc (Qb p)) T.KK r := by
  rw [decomposition_act_eq_act_atEveryPrime T hd]
  exact T.fixX ⟨_, hd⟩ (CrossedProductTowers.CrossedProductGroupAtEveryPrime.right_inl d) r

theorem decomposition_act_algebraMap_const_atEveryPrime {d : X.F} (hd : d ∈ T.D) (s : Qb p) :
    T.a d (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
  exact decomposition_act_algebraMap_ratFunc_atEveryPrime T hd _

theorem eq_of_decomposition_act_eq_atEveryPrime {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) : d = d' := by
  have e : T.act ⟨_, hd⟩ = T.act ⟨_, hd'⟩ := by
    ext z
    rw [← decomposition_act_eq_act_atEveryPrime T hd, ← decomposition_act_eq_act_atEveryPrime T hd', h]
  have := congrArg Subtype.val (T.faith e)
  exact CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl_injective this

def towerActRingEquivAtEveryPrime {d : X.F} (hd : d ∈ T.D) : T.KK ≃+* T.KK := T.act ⟨_, hd⟩

theorem towerActRingEquiv_apply_atEveryPrime {d : X.F} (hd : d ∈ T.D) (z : T.KK) : towerActRingEquivAtEveryPrime T hd z = T.a d z := (decomposition_act_eq_act_atEveryPrime T hd z).symm

theorem exists_open_subgroup_act_eq_self_atEveryPrime (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ T.D ⊓ N, T.a d z = z := by
  obtain ⟨N, U, hN, -, h⟩ := T.cont z
  refine ⟨N, hN, fun d hd => ?_⟩
  rw [decomposition_act_eq_act_atEveryPrime T hd.1]
  refine h ⟨_, hd.1⟩ ?_ ?_
  · simpa using hd.2
  · simp only [CrossedProductTowers.CrossedProductGroupAtEveryPrime.right_inl, OneMemClass.coe_one]
    exact U.one_mem

theorem fixedField_antitone_mem_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) {z : T.KK} (hz : z ∈ T.M V) : z ∈ T.M V' :=
  fun d hd => hz d ⟨hd.1, h hd.2⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

def infInclusionToActingGroupAtEveryPrime : ↥(T.D ⊓ V) →* T.E where
  toFun d := ⟨CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d.1, d.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' d d' := Subtype.ext (map_mul _ _ _)

def infActionOnTowerAtEveryPrime : ↥(T.D ⊓ V) →* RingAut T.KK := T.act.comp (infInclusionToActingGroupAtEveryPrime T V)

theorem infActionOnTower_apply_atEveryPrime (d : ↥(T.D ⊓ V)) (z : T.KK) : infActionOnTowerAtEveryPrime T V d z = T.a d z :=
  (decomposition_act_eq_act_atEveryPrime T d.2.1 z).symm

theorem finite_orbit_infActionOnTower_atEveryPrime (z : T.KK) : (Set.range fun d : ↥(T.D ⊓ V) => infActionOnTowerAtEveryPrime T V d z).Finite := by
  classical
  obtain ⟨N, hN, hz⟩ := exists_open_subgroup_act_eq_self_atEveryPrime T z
  have : Finite (X.F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun q : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V) =>
    infActionOnTowerAtEveryPrime T V (Quotient.out q) z)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(d : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (T.D ⊓ V)) d
  show infActionOnTowerAtEveryPrime T V (Quotient.out (QuotientGroup.mk d)) z = _
  rw [hh, map_mul, RingAut.mul_apply]
  congr 1
  rw [infActionOnTower_apply_atEveryPrime]
  exact hz _ ⟨(h : ↥(T.D ⊓ V)).2.1, Subgroup.mem_subgroupOf.mp h.2⟩

theorem mem_range_algebraMap_of_infActionOnTower_fixed_atEveryPrime (z : T.KK) (h : ∀ d : ↥(T.D ⊓ V), infActionOnTowerAtEveryPrime T V d z = z) :
    z ∈ Set.range (algebraMap (T.M V) T.KK) :=
  ⟨⟨z, fun d hd => by rw [← infActionOnTower_apply_atEveryPrime T V ⟨d, hd⟩]; exact h _⟩, rfl⟩

instance instCharZeroTowerFieldAtEveryPrime : CharZero T.KK :=
  charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective

theorem normal_tower_over_fixedField₂_atEveryPrime : Normal (T.M V) T.KK := normal_of_finite_orbits_of_fixed_mem_range (infActionOnTowerAtEveryPrime T V) (finite_orbit_infActionOnTower_atEveryPrime T V) (mem_range_algebraMap_of_infActionOnTower_fixed_atEveryPrime T V)

theorem isGalois_tower_over_fixedField₂_atEveryPrime : IsGalois (T.M V) T.KK := by
  have hn := normal_tower_over_fixedField₂_atEveryPrime T V
  have : CharZero (T.M V) := charZero_of_injective_algebraMap (algebraMap (RatFunc (Qb p)) (T.M V)).injective
  exact IsGalois.mk

def infToTowerGaloisGroupAtEveryPrime : ↥(T.D ⊓ V) →* (T.KK ≃ₐ[T.M V] T.KK) where
  toFun d := AlgEquiv.ofRingEquiv (f := infActionOnTowerAtEveryPrime T V d) (fun x => by
    rw [infActionOnTower_apply_atEveryPrime]; exact x.2 d.1 d.2)
  map_one' := by ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_one, AlgEquiv.one_apply]; rfl
  map_mul' d d' := by
    ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_mul, AlgEquiv.mul_apply]; rfl

theorem infToTowerGaloisGroup_apply_atEveryPrime (d : ↥(T.D ⊓ V)) (z : T.KK) : infToTowerGaloisGroupAtEveryPrime T V d z = T.a d z :=
  infActionOnTower_apply_atEveryPrime T V d z

theorem infToTowerGaloisGroup_injective_atEveryPrime : Function.Injective (infToTowerGaloisGroupAtEveryPrime T V) := by
  intro d d' h
  apply Subtype.ext
  refine eq_of_decomposition_act_eq_atEveryPrime T d.2.1 d'.2.1 fun z => ?_
  rw [← infToTowerGaloisGroup_apply_atEveryPrime, ← infToTowerGaloisGroup_apply_atEveryPrime, h]

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem ga_closedInf_atEveryPrime (hV : IsOpen (V : Set X.F)) : IsClosed ((T.D ⊓ V : Subgroup X.F) : Set X.F) := by
  rw [Subgroup.coe_inf]
  exact T.D_closed.inter (V.isClosed_of_isOpen hV)

theorem compactSpace_inf_of_isOpen₂_atEveryPrime (hV : IsOpen (V : Set X.F)) : CompactSpace ↥(T.D ⊓ V) :=
  isCompact_iff_compactSpace.mp (ga_closedInf_atEveryPrime T V hV).isCompact

theorem ga_fixOpenSubgroup_atEveryPrime {n : ℕ} (s : Fin n → T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ d ∈ T.D ⊓ N, ∀ i, T.a d (s i) = s i := by
  choose N hN hfix using fun i => exists_open_subgroup_act_eq_self_atEveryPrime T (s i)
  refine ⟨⨅ i, N i, ?_, fun d hd i => hfix i d ⟨hd.1, iInf_le N i hd.2⟩⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hN

theorem continuous_infToTowerGaloisGroup_atEveryPrime : Continuous (infToTowerGaloisGroupAtEveryPrime T V) := by
  apply continuous_of_continuousAt_one (infToTowerGaloisGroupAtEveryPrime T V)
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).mp hU
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := T.M V) (M := E)
  obtain ⟨N, hN, hfix⟩ := ga_fixOpenSubgroup_atEveryPrime T (fun i => ((s i : E) : T.KK))
  have hO : IsOpen {d : ↥(T.D ⊓ V) | (d : X.F) ∈ N} := hN.preimage continuous_subtype_val
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hO.mem_nhds N.one_mem) fun d hd => hEU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have e : ((infToTowerGaloisGroupAtEveryPrime T V d).toLinearMap.comp E.val.toLinearMap : E →ₗ[T.M V] T.KK) = E.val.toLinearMap := by
    refine LinearMap.ext_on_range hs fun i => ?_
    show infToTowerGaloisGroupAtEveryPrime T V d ((s i : E) : T.KK) = ((s i : E) : T.KK)
    rw [infToTowerGaloisGroup_apply_atEveryPrime]
    exact hfix d ⟨d.2.1, hd⟩ i
  exact congrArg (fun f => f (⟨x, hx⟩ : E)) e

theorem infToTowerGaloisGroup_surjective_atEveryPrime (hV : IsOpen (V : Set X.F)) : Function.Surjective (infToTowerGaloisGroupAtEveryPrime T V) := by
  have : IsGalois (T.M V) T.KK := isGalois_tower_over_fixedField₂_atEveryPrime T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_inf_of_isOpen₂_atEveryPrime T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hc : IsClosed ((infToTowerGaloisGroupAtEveryPrime T V).range : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range (continuous_infToTowerGaloisGroup_atEveryPrime T V)).isClosed
  let H : ClosedSubgroup (T.KK ≃ₐ[T.M V] T.KK) := ⟨(infToTowerGaloisGroupAtEveryPrime T V).range, hc⟩
  have hb : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [IntermediateField.mem_fixedField_iff] at hx
    rw [IntermediateField.mem_bot]
    refine mem_range_algebraMap_of_infActionOnTower_fixed_atEveryPrime T V x fun d => ?_
    rw [infActionOnTower_apply_atEveryPrime, ← infToTowerGaloisGroup_apply_atEveryPrime]
    exact hx _ ⟨d, rfl⟩
  have h := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hb, IntermediateField.fixingSubgroup_bot] at h
  intro σ
  have hσ : σ ∈ H.toSubgroup := h ▸ Subgroup.mem_top σ
  obtain ⟨d, hd⟩ := hσ
  exact ⟨d, hd⟩

theorem existsUnique_mem_inf_act_eq_algEquiv_atEveryPrime (hV : IsOpen (V : Set X.F)) (γ : T.KK ≃ₐ[T.M V] T.KK) :
    ∃! d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ z = T.a d z := by
  obtain ⟨d, rfl⟩ := infToTowerGaloisGroup_surjective_atEveryPrime T V hV γ
  refine ⟨d, ⟨d.2, fun z => infToTowerGaloisGroup_apply_atEveryPrime T V d z⟩, fun d' ⟨hd', h⟩ => ?_⟩
  have := infToTowerGaloisGroup_injective_atEveryPrime T V (a₁ := ⟨d', hd'⟩) (a₂ := d) (AlgEquiv.ext fun z => by
    rw [infToTowerGaloisGroup_apply_atEveryPrime, infToTowerGaloisGroup_apply_atEveryPrime, ← h, infToTowerGaloisGroup_apply_atEveryPrime])
  exact congrArg Subtype.val this

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

def fixedIntermediateField₅AtEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) : IntermediateField (T.M V) T.KK :=
  Subfield.toIntermediateField (T.M V').toSubfield fun x => fixedField_antitone_mem_atEveryPrime T h x.2

theorem infToTowerGaloisGroup_mem_fixingSubgroup_iff_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) (d : ↥(T.D ⊓ V)) :
    infToTowerGaloisGroupAtEveryPrime T V d ∈ (fixedIntermediateField₅AtEveryPrime T h).fixingSubgroup ↔ (d : X.F) ∈ V' := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hf
    let γ : T.KK ≃ₐ[T.M V'] T.KK := AlgEquiv.ofRingEquiv (f := infActionOnTowerAtEveryPrime T V d) (fun x => by
      show infActionOnTowerAtEveryPrime T V d (x : T.KK) = x
      rw [infActionOnTower_apply_atEveryPrime, ← infToTowerGaloisGroup_apply_atEveryPrime]; exact hf _ x.2)
    obtain ⟨d'', ⟨hd'', hγ⟩, -⟩ := existsUnique_mem_inf_act_eq_algEquiv_atEveryPrime T V' hV' γ
    have e : (d : X.F) = d'' := eq_of_decomposition_act_eq_atEveryPrime T d.2.1 hd''.1 fun z => by
      rw [← hγ z]; exact (infActionOnTower_apply_atEveryPrime T V d z).symm
    rw [e]; exact hd''.2
  · intro hd x hx
    rw [infToTowerGaloisGroup_apply_atEveryPrime]
    exact hx _ ⟨d.2.1, hd⟩

theorem fixingSubgroup_fixedIntermediateField_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    (fixedIntermediateField₅AtEveryPrime T h).fixingSubgroup = ((T.D ⊓ V').subgroupOf (T.D ⊓ V)).map (infToTowerGaloisGroupAtEveryPrime T V) := by
  ext σ
  obtain ⟨d, rfl⟩ := infToTowerGaloisGroup_surjective_atEveryPrime T V hV σ
  rw [infToTowerGaloisGroup_mem_fixingSubgroup_iff_atEveryPrime T h hV', Subgroup.mem_map]
  constructor
  · intro hd
    exact ⟨d, Subgroup.mem_subgroupOf.mpr ⟨d.2.1, hd⟩, rfl⟩
  · rintro ⟨d', hd', e⟩
    rw [← infToTowerGaloisGroup_injective_atEveryPrime T V e]
    exact (Subgroup.mem_subgroupOf.mp hd').2

theorem finrank_fixedIntermediateField_eq_relIndex₂_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    Module.finrank (T.M V) (fixedIntermediateField₅AtEveryPrime T h) = (T.D ⊓ V').relIndex (T.D ⊓ V) := by
  have : IsGalois (T.M V) T.KK := isGalois_tower_over_fixedField₂_atEveryPrime T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedIntermediateField_atEveryPrime T h hV hV',
    Subgroup.index_map_of_bijective ⟨infToTowerGaloisGroup_injective_atEveryPrime T V, infToTowerGaloisGroup_surjective_atEveryPrime T V hV⟩]
  rfl

theorem relIndex_inf_ne_zero_of_isOpen₂_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) :
    (T.D ⊓ V').relIndex (T.D ⊓ V) ≠ 0 := by
  have : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  have : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have e : (T.D ⊓ V').subgroupOf (T.D ⊓ V) = V'.subgroupOf (T.D ⊓ V) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.2, fun h' => ⟨x.2.1, h'⟩⟩
  rw [Subgroup.relIndex, e]
  exact Subgroup.FiniteIndex.index_ne_zero

def fixedIntermediateFieldLinearEquiv₂AtEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) : fixedIntermediateField₅AtEveryPrime T h ≃ₗ[RatFunc (Qb p)] T.M V' where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem finiteDimensional_ratFunc_fixedField_top₂_atEveryPrime : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤) := by
  obtain ⟨B, hB⟩ := T.fin
  have hle : Subalgebra.toSubmodule (T.M ⊤).toSubalgebra ≤
      Submodule.span (RatFunc (Qb p)) (B : Set T.KK) := by
    intro z hz
    refine hB z fun e he => ?_
    have ee : (e : CrossedProductGroupAtEveryPrime A) = CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (e : CrossedProductGroupAtEveryPrime A).left :=
      CrossedProductTowers.CrossedProductGroupAtEveryPrime.ext rfl (by rw [he, CrossedProductTowers.CrossedProductGroupAtEveryPrime.right_inl])
    have hd : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (e : CrossedProductGroupAtEveryPrime A).left ∈ T.E := ee ▸ e.2
    have h1 : T.a (e : CrossedProductGroupAtEveryPrime A).left z = z := hz _ ⟨hd, Subgroup.mem_top _⟩
    rw [decomposition_act_eq_act_atEveryPrime T hd] at h1
    have e2 : e = ⟨_, hd⟩ := Subtype.ext ee
    rw [e2]; exact h1
  have : FiniteDimensional (RatFunc (Qb p)) (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) :=
    Submodule.finiteDimensional_of_le hle
  let e : (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) ≃ₗ[RatFunc (Qb p)] T.M ⊤ :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

theorem finiteDimensional_ratFunc_fixedField₂_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) : FiniteDimensional (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_ratFunc_fixedField_top₂_atEveryPrime T
  have h : V ≤ ⊤ := le_top
  have hpos : 0 < Module.finrank (T.M ⊤) (fixedIntermediateField₅AtEveryPrime T h) := by
    rw [finrank_fixedIntermediateField_eq_relIndex₂_atEveryPrime T h (isOpen_coe_top_subgroup_atEveryPrime) hV]; exact Nat.pos_of_ne_zero (relIndex_inf_ne_zero_of_isOpen₂_atEveryPrime T h hV)
  have : FiniteDimensional (T.M ⊤) (fixedIntermediateField₅AtEveryPrime T h) := Module.finite_of_finrank_pos hpos
  have : Module.Finite (RatFunc (Qb p)) (fixedIntermediateField₅AtEveryPrime T h) := Module.Finite.trans (T.M ⊤) (fixedIntermediateField₅AtEveryPrime T h)
  exact Module.Finite.equiv (fixedIntermediateFieldLinearEquiv₂AtEveryPrime T h)

theorem finrank_fixedField_eq_relIndex_mul₄_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F))
    (h : V' ≤ V) : Module.finrank (RatFunc (Qb p)) (T.M V') =
      (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  rw [← (fixedIntermediateFieldLinearEquiv₂AtEveryPrime T h).finrank_eq, ← Module.finrank_mul_finrank (RatFunc (Qb p)) (T.M V) (fixedIntermediateField₅AtEveryPrime T h),
    finrank_fixedIntermediateField_eq_relIndex₂_atEveryPrime T h hV hV', mul_comm]

theorem exists_open_mem_fixedField₂_atEveryPrime (z : T.KK) : ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V' := by
  obtain ⟨N, hN, hz⟩ := exists_open_subgroup_act_eq_self_atEveryPrime T z
  exact ⟨N, hN, hz⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem proP_tower_galois_group_atEveryPrime (hV : IsOpen (V : Set X.F)) : ProP p (T.KK ≃ₐ[T.M V] T.KK) := by
  intro N hN _
  have hU : IsOpen ((N.comap (infToTowerGaloisGroupAtEveryPrime T V) : Subgroup ↥(T.D ⊓ V)) : Set ↥(T.D ⊓ V)) :=
    hN.preimage (continuous_infToTowerGaloisGroup_atEveryPrime T V)
  rw [← Subgroup.index_comap_of_surjective N (infToTowerGaloisGroup_surjective_atEveryPrime T V hV)]
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have h1 : (1 : X.F) ∈ W := by
    have : (1 : ↥(T.D ⊓ V)) ∈ Subtype.val ⁻¹' W := by
      rw [hWU]; exact (N.comap (infToTowerGaloisGroupAtEveryPrime T V)).one_mem
    exact this
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  have hle : N'.toSubgroup.subgroupOf (T.D ⊓ V) ≤ N.comap (infToTowerGaloisGroupAtEveryPrime T V) := by
    intro x hx
    have : x ∈ Subtype.val ⁻¹' W := hN' (Subgroup.mem_subgroupOf.mp hx)
    rw [hWU] at this; exact this
  obtain ⟨n, hn⟩ := (ga_proPGroup_atEveryPrime (p := p) (X := X)) N'.toSubgroup N'.isOpen' (inferInstance : (N'.toSubgroup).Normal)
  have hd : (N.comap (infToTowerGaloisGroupAtEveryPrime T V)).index ∣ p ^ n := by
    refine (Subgroup.index_dvd_of_le hle).trans ?_
    rw [← hn]
    exact Subgroup.relIndex_dvd_index_of_normal (H := N'.toSubgroup) (K := T.D ⊓ V)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  exact ⟨m, hm⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

instance ga_tower_atEveryPrime : IsScalarTower (Qb p) (T.M V) T.KK :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem place_comap_fixedField_ne_top₄_atEveryPrime (O : Place (Qb p) T.KK) : O.1.comap (algebraMap (T.M V) T.KK) ≠ ⊤ := by
  intro htop
  apply O.2.2
  rw [eq_top_iff]
  intro z _
  have hall : ∀ c : T.M V, algebraMap (T.M V) T.KK c ∈ O.1 := fun c => by
    have : c ∈ O.1.comap (algebraMap (T.M V) T.KK) := by rw [htop]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨P, hPm, hPz⟩ := (normal_tower_over_fixedField₂_atEveryPrime T V).isIntegral z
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

def placeBelowInFixedFieldAtEveryPrime (O : Place (Qb p) T.KK) : Place (Qb p) (T.M V) :=
  ⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact O.2.1 c,
    place_comap_fixedField_ne_top₄_atEveryPrime T V O⟩

theorem placeBelowInFixedField_val_atEveryPrime (O : Place (Qb p) T.KK) : (placeBelowInFixedFieldAtEveryPrime T V O).1 = O.1.comap (algebraMap (T.M V) T.KK) := rfl

theorem isParameter_of_isUniformizer_atEveryPrime (O : Place (Qb p) T.KK) {t : T.M V} (ht : IsUnif (placeBelowInFixedFieldAtEveryPrime T V O) t) : T.Par V O (t : T.KK) := by
  obtain ⟨h0, h1, h2⟩ := ht
  refine ⟨t.2, fun h => h0 (Subtype.ext h), (comap_valuation_lt_one_iff₆ _ O.1 t).mp h1, fun z hz hzv => ?_⟩
  have h3 := h2 ⟨z, hz⟩ ((comap_valuation_lt_one_iff₆ (algebraMap (T.M V) T.KK) O.1 ⟨z, hz⟩).mpr hzv)
  exact (comap_valuation_le_iff₅ (algebraMap (T.M V) T.KK) O.1 h0).mp h3

theorem exists_uniformizer_isParameter_atEveryPrime (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ t : T.M V, IsUnif (placeBelowInFixedFieldAtEveryPrime T V O) t ∧ T.Par V O (t : T.KK) := by
  have := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  obtain ⟨t, ht⟩ := exists_isUnif_thm (placeBelowInFixedFieldAtEveryPrime T V O)
  exact ⟨t, ht, isParameter_of_isUniformizer_atEveryPrime T V O ht⟩

theorem valuation_eq_of_isParameter_atEveryPrime {O : Place (Qb p) T.KK} {t t' : T.KK} (ht : T.Par V O t) (ht' : T.Par V O t') :
    O.1.valuation t = O.1.valuation t' :=
  le_antisymm (ht'.2.2.2 t ht.1 ht.2.2.1) (ht.2.2.2 t' ht'.1 ht'.2.2.1)

theorem same_trace_iff_exists_moves₂_atEveryPrime (hV : IsOpen (V : Set X.F)) (O O' : Place (Qb p) T.KK) :
    (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.GaussTowerMapsPlace d O O' := by
  constructor
  · intro h
    have : IsGalois (T.M V) T.KK := isGalois_tower_over_fixedField₂_atEveryPrime T V
    obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := T.M V) O.1 O'.1 fun x => h x x.2
    obtain ⟨d, rfl⟩ := infToTowerGaloisGroup_surjective_atEveryPrime T V hV δ
    refine ⟨d, d.2.2, d.2.1, fun z => ?_⟩
    rw [hδ z, infToTowerGaloisGroup_apply_atEveryPrime]
  · rintro ⟨d, hdV, hd, hm⟩ z hz
    rw [hm z, hz d ⟨hd, hdV⟩]

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end
