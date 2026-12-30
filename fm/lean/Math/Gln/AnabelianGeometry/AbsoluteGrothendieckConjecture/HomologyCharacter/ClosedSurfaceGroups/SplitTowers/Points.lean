import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Defs

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith.mk
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith.mk
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g mk n x)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base.mk
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base.mk (inj)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base.mk
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
export _root_.AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.GA (ga_proPGroup isOpen_top_kernel_subgroup)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.GA (IsDerivationAlong₂ mem_gaussField_of_mem_constants comap_valuation_le_iff₅ epsK_ne_zero epsK_isPrimitiveRoot epsK_succ_pow normal_of_finite_orbits_of_fixed_mem_range ratFunc_map_mem_subfield_of_const_of_X image_zpowers_eq_zpowers_map derivationAlongKernel gaussField_le_of_genOver₂ derivationAlong_eq_zero_of_isIntegral)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.GA (constExt_padicComplex_X coeff_eq_zero_of_linearIndependent_constExt₂ exists_genOver_forall_mem_of_isAlgebraic genOver_gaussField_self isAlgebraicOverSubfield_of_genOver₃ exists_ratFunc_ringHom_X_eq_of_not_mem_constants theta_mem_gaussField₄ theta_not_mem_constants isLogDerivations_apply_eq_of_mem)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre.mk
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre.mk
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0.mk
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0.mk


section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A)
theorem towerAction_eq_act_of_inl_mem₂ {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := by
  simp only [Pre0.a, dif_pos h]

theorem towerAction_algebraMap_ratFunc {d : X.F} (hd : d ∈ T.D) (r : RatFunc (Qb p)) :
    T.a d (algebraMap (RatFunc (Qb p)) T.KK r) = algebraMap (RatFunc (Qb p)) T.KK r := by
  rw [towerAction_eq_act_of_inl_mem₂ T hd]
  exact T.fixX ⟨_, hd⟩ (SemidirectProduct.right_inl d) r

theorem towerAction_algebraMap_const {d : X.F} (hd : d ∈ T.D) (s : Qb p) :
    T.a d (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
  exact towerAction_algebraMap_ratFunc T hd _

theorem eq_of_forall_towerAction_eq {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) : d = d' := by
  have e : T.act ⟨_, hd⟩ = T.act ⟨_, hd'⟩ := by
    ext z
    rw [← towerAction_eq_act_of_inl_mem₂ T hd, ← towerAction_eq_act_of_inl_mem₂ T hd', h]
  have := congrArg Subtype.val (T.faith e)
  exact SemidirectProduct.inl_injective this

def splitGeometricRingAut {d : X.F} (hd : d ∈ T.D) : T.KK ≃+* T.KK := T.act ⟨_, hd⟩

theorem splitGeometricRingAut_apply {d : X.F} (hd : d ∈ T.D) (z : T.KK) : splitGeometricRingAut T hd z = T.a d z := (towerAction_eq_act_of_inl_mem₂ T hd z).symm

theorem exists_open_subgroup_fixing₂ (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ T.D ⊓ N, T.a d z = z := by
  obtain ⟨N, U, hN, -, h⟩ := T.cont z
  refine ⟨N, hN, fun d hd => ?_⟩
  rw [towerAction_eq_act_of_inl_mem₂ T hd.1]
  refine h ⟨_, hd.1⟩ ?_ ?_
  · simpa using hd.2
  · simp only [SemidirectProduct.right_inl, OneMemClass.coe_one]
    exact U.one_mem

theorem mem_fixedField_of_le₂ {V V' : Subgroup X.F} (h : V' ≤ V) {z : T.KK} (hz : z ∈ T.M V) : z ∈ T.M V' :=
  fun d hd => hz d ⟨hd.1, h hd.2⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open Polynomial
noncomputable section
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)
def splitGeometricInclusion : ↥(T.D ⊓ V) →* T.E where
  toFun d := ⟨SemidirectProduct.inl d.1, d.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' d d' := Subtype.ext (map_mul _ _ _)

def splitGeometricAction : ↥(T.D ⊓ V) →* RingAut T.KK := T.act.comp (splitGeometricInclusion T V)

theorem splitGeometricAction_apply (d : ↥(T.D ⊓ V)) (z : T.KK) : splitGeometricAction T V d z = T.a d z :=
  (towerAction_eq_act_of_inl_mem₂ T d.2.1 z).symm

theorem finite_orbit_splitGeometricAction (z : T.KK) : (Set.range fun d : ↥(T.D ⊓ V) => splitGeometricAction T V d z).Finite := by
  classical
  obtain ⟨N, hN, hz⟩ := exists_open_subgroup_fixing₂ T z
  have : Finite (X.F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun q : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V) =>
    splitGeometricAction T V (Quotient.out q) z)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(d : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (T.D ⊓ V)) d
  show splitGeometricAction T V (Quotient.out (QuotientGroup.mk d)) z = _
  rw [hh, map_mul, RingAut.mul_apply]
  congr 1
  rw [splitGeometricAction_apply]
  exact hz _ ⟨(h : ↥(T.D ⊓ V)).2.1, Subgroup.mem_subgroupOf.mp h.2⟩

theorem mem_range_algebraMap_of_splitGeometricAction_fixed (z : T.KK) (h : ∀ d : ↥(T.D ⊓ V), splitGeometricAction T V d z = z) :
    z ∈ Set.range (algebraMap (T.M V) T.KK) :=
  ⟨⟨z, fun d hd => by rw [← splitGeometricAction_apply T V ⟨d, hd⟩]; exact h _⟩, rfl⟩

instance instCharZeroTowerField : CharZero T.KK :=
  charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective

theorem normal_over_fixedField : Normal (T.M V) T.KK := normal_of_finite_orbits_of_fixed_mem_range (splitGeometricAction T V) (finite_orbit_splitGeometricAction T V) (mem_range_algebraMap_of_splitGeometricAction_fixed T V)

theorem isGalois_over_fixedField : IsGalois (T.M V) T.KK := by
  have hn := normal_over_fixedField T V
  have : CharZero (T.M V) := charZero_of_injective_algebraMap (algebraMap (RatFunc (Qb p)) (T.M V)).injective
  exact IsGalois.mk

def splitToGaloisGroup : ↥(T.D ⊓ V) →* (T.KK ≃ₐ[T.M V] T.KK) where
  toFun d := AlgEquiv.ofRingEquiv (f := splitGeometricAction T V d) (fun x => by
    rw [splitGeometricAction_apply]; exact x.2 d.1 d.2)
  map_one' := by ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_one, AlgEquiv.one_apply]; rfl
  map_mul' d d' := by
    ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_mul, AlgEquiv.mul_apply]; rfl

theorem splitToGaloisGroup_apply (d : ↥(T.D ⊓ V)) (z : T.KK) : splitToGaloisGroup T V d z = T.a d z :=
  splitGeometricAction_apply T V d z

theorem splitToGaloisGroup_injective : Function.Injective (splitToGaloisGroup T V) := by
  intro d d' h
  apply Subtype.ext
  refine eq_of_forall_towerAction_eq T d.2.1 d'.2.1 fun z => ?_
  rw [← splitToGaloisGroup_apply, ← splitToGaloisGroup_apply, h]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)
theorem ga_closedInf (hV : IsOpen (V : Set X.F)) : IsClosed ((T.D ⊓ V : Subgroup X.F) : Set X.F) := by
  rw [Subgroup.coe_inf]
  exact T.D_closed.inter (V.isClosed_of_isOpen hV)

theorem compactSpace_geometric_inf_of_isOpen (hV : IsOpen (V : Set X.F)) : CompactSpace ↥(T.D ⊓ V) :=
  isCompact_iff_compactSpace.mp (ga_closedInf T V hV).isCompact

theorem ga_fixOpenSubgroup {n : ℕ} (s : Fin n → T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ d ∈ T.D ⊓ N, ∀ i, T.a d (s i) = s i := by
  choose N hN hfix using fun i => exists_open_subgroup_fixing₂ T (s i)
  refine ⟨⨅ i, N i, ?_, fun d hd i => hfix i d ⟨hd.1, iInf_le N i hd.2⟩⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hN

theorem continuous_splitToGaloisGroup : Continuous (splitToGaloisGroup T V) := by
  apply continuous_of_continuousAt_one (splitToGaloisGroup T V)
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).mp hU
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := T.M V) (M := E)
  obtain ⟨N, hN, hfix⟩ := ga_fixOpenSubgroup T (fun i => ((s i : E) : T.KK))
  have hO : IsOpen {d : ↥(T.D ⊓ V) | (d : X.F) ∈ N} := hN.preimage continuous_subtype_val
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hO.mem_nhds N.one_mem) fun d hd => hEU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have e : ((splitToGaloisGroup T V d).toLinearMap.comp E.val.toLinearMap : E →ₗ[T.M V] T.KK) = E.val.toLinearMap := by
    refine LinearMap.ext_on_range hs fun i => ?_
    show splitToGaloisGroup T V d ((s i : E) : T.KK) = ((s i : E) : T.KK)
    rw [splitToGaloisGroup_apply]
    exact hfix d ⟨d.2.1, hd⟩ i
  exact congrArg (fun f => f (⟨x, hx⟩ : E)) e

theorem splitToGaloisGroup_surjective (hV : IsOpen (V : Set X.F)) : Function.Surjective (splitToGaloisGroup T V) := by
  have : IsGalois (T.M V) T.KK := isGalois_over_fixedField T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_geometric_inf_of_isOpen T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hc : IsClosed ((splitToGaloisGroup T V).range : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range (continuous_splitToGaloisGroup T V)).isClosed
  let H : ClosedSubgroup (T.KK ≃ₐ[T.M V] T.KK) := ⟨(splitToGaloisGroup T V).range, hc⟩
  have hb : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [IntermediateField.mem_fixedField_iff] at hx
    rw [IntermediateField.mem_bot]
    refine mem_range_algebraMap_of_splitGeometricAction_fixed T V x fun d => ?_
    rw [splitGeometricAction_apply, ← splitToGaloisGroup_apply]
    exact hx _ ⟨d, rfl⟩
  have h := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hb, IntermediateField.fixingSubgroup_bot] at h
  intro σ
  have hσ : σ ∈ H.toSubgroup := h ▸ Subgroup.mem_top σ
  obtain ⟨d, hd⟩ := hσ
  exact ⟨d, hd⟩

theorem existsUnique_geometric_eq_algEquiv (hV : IsOpen (V : Set X.F)) (γ : T.KK ≃ₐ[T.M V] T.KK) :
    ∃! d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ z = T.a d z := by
  obtain ⟨d, rfl⟩ := splitToGaloisGroup_surjective T V hV γ
  refine ⟨d, ⟨d.2, fun z => splitToGaloisGroup_apply T V d z⟩, fun d' ⟨hd', h⟩ => ?_⟩
  have := splitToGaloisGroup_injective T V (a₁ := ⟨d', hd'⟩) (a₂ := d) (AlgEquiv.ext fun z => by
    rw [splitToGaloisGroup_apply, splitToGaloisGroup_apply, ← h, splitToGaloisGroup_apply])
  exact congrArg Subtype.val this

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A)
def splitFixedIntermediateField {V V' : Subgroup X.F} (h : V' ≤ V) : IntermediateField (T.M V) T.KK :=
  Subfield.toIntermediateField (T.M V').toSubfield fun x => mem_fixedField_of_le₂ T h x.2

theorem splitToGaloisGroup_mem_fixingSubgroup_iff {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) (d : ↥(T.D ⊓ V)) :
    splitToGaloisGroup T V d ∈ (splitFixedIntermediateField T h).fixingSubgroup ↔ (d : X.F) ∈ V' := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hf
    let γ : T.KK ≃ₐ[T.M V'] T.KK := AlgEquiv.ofRingEquiv (f := splitGeometricAction T V d) (fun x => by
      show splitGeometricAction T V d (x : T.KK) = x
      rw [splitGeometricAction_apply, ← splitToGaloisGroup_apply]; exact hf _ x.2)
    obtain ⟨d'', ⟨hd'', hγ⟩, -⟩ := existsUnique_geometric_eq_algEquiv T V' hV' γ
    have e : (d : X.F) = d'' := eq_of_forall_towerAction_eq T d.2.1 hd''.1 fun z => by
      rw [← hγ z]; exact (splitGeometricAction_apply T V d z).symm
    rw [e]; exact hd''.2
  · intro hd x hx
    rw [splitToGaloisGroup_apply]
    exact hx _ ⟨d.2.1, hd⟩

theorem fixingSubgroup_splitFixedIntermediateField {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    (splitFixedIntermediateField T h).fixingSubgroup = ((T.D ⊓ V').subgroupOf (T.D ⊓ V)).map (splitToGaloisGroup T V) := by
  ext σ
  obtain ⟨d, rfl⟩ := splitToGaloisGroup_surjective T V hV σ
  rw [splitToGaloisGroup_mem_fixingSubgroup_iff T h hV', Subgroup.mem_map]
  constructor
  · intro hd
    exact ⟨d, Subgroup.mem_subgroupOf.mpr ⟨d.2.1, hd⟩, rfl⟩
  · rintro ⟨d', hd', e⟩
    rw [← splitToGaloisGroup_injective T V e]
    exact (Subgroup.mem_subgroupOf.mp hd').2

theorem finrank_splitFixedIntermediateField {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    Module.finrank (T.M V) (splitFixedIntermediateField T h) = (T.D ⊓ V').relIndex (T.D ⊓ V) := by
  have : IsGalois (T.M V) T.KK := isGalois_over_fixedField T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_splitFixedIntermediateField T h hV hV',
    Subgroup.index_map_of_bijective ⟨splitToGaloisGroup_injective T V, splitToGaloisGroup_surjective T V hV⟩]
  rfl

theorem relIndex_geometric_inf_ne_zero {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) :
    (T.D ⊓ V').relIndex (T.D ⊓ V) ≠ 0 := by
  have : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  have : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have e : (T.D ⊓ V').subgroupOf (T.D ⊓ V) = V'.subgroupOf (T.D ⊓ V) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.2, fun h' => ⟨x.2.1, h'⟩⟩
  rw [Subgroup.relIndex, e]
  exact Subgroup.FiniteIndex.index_ne_zero

def splitFixedIntermediateFieldEquiv {V V' : Subgroup X.F} (h : V' ≤ V) : splitFixedIntermediateField T h ≃ₗ[RatFunc (Qb p)] T.M V' where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A)

theorem finiteDimensional_fixedField_top₃ : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤) := by
  obtain ⟨B, hB⟩ := T.fin
  have hle : Subalgebra.toSubmodule (T.M ⊤).toSubalgebra ≤
      Submodule.span (RatFunc (Qb p)) (B : Set T.KK) := by
    intro z hz
    refine hB z fun e he => ?_
    have ee : (e : GaloisSemidirectProduct A) = SemidirectProduct.inl (e : GaloisSemidirectProduct A).left :=
      SemidirectProduct.ext rfl (by rw [he, SemidirectProduct.right_inl])
    have hd : SemidirectProduct.inl (e : GaloisSemidirectProduct A).left ∈ T.E := ee ▸ e.2
    have h1 : T.a (e : GaloisSemidirectProduct A).left z = z := hz _ ⟨hd, Subgroup.mem_top _⟩
    rw [towerAction_eq_act_of_inl_mem₂ T hd] at h1
    have e2 : e = ⟨_, hd⟩ := Subtype.ext ee
    rw [e2]; exact h1
  have : FiniteDimensional (RatFunc (Qb p)) (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) :=
    Submodule.finiteDimensional_of_le hle
  let e : (Subalgebra.toSubmodule (T.M ⊤).toSubalgebra) ≃ₗ[RatFunc (Qb p)] T.M ⊤ :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

theorem finiteDimensional_fixedField_of_isOpen₅ {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) : FiniteDimensional (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_fixedField_top₃ T
  have h : V ≤ ⊤ := le_top
  have hpos : 0 < Module.finrank (T.M ⊤) (splitFixedIntermediateField T h) := by
    rw [finrank_splitFixedIntermediateField T h (isOpen_top_kernel_subgroup) hV]; exact Nat.pos_of_ne_zero (relIndex_geometric_inf_ne_zero T h hV)
  have : FiniteDimensional (T.M ⊤) (splitFixedIntermediateField T h) := Module.finite_of_finrank_pos hpos
  have : Module.Finite (RatFunc (Qb p)) (splitFixedIntermediateField T h) := Module.Finite.trans (T.M ⊤) (splitFixedIntermediateField T h)
  exact Module.Finite.equiv (splitFixedIntermediateFieldEquiv T h)

theorem finrank_fixedField_eq_relIndex_mul₃ {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F))
    (h : V' ≤ V) : Module.finrank (RatFunc (Qb p)) (T.M V') =
      (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V) := by
  have := finiteDimensional_fixedField_of_isOpen₅ T hV
  rw [← (splitFixedIntermediateFieldEquiv T h).finrank_eq, ← Module.finrank_mul_finrank (RatFunc (Qb p)) (T.M V) (splitFixedIntermediateField T h),
    finrank_splitFixedIntermediateField T h hV hV', mul_comm]

theorem exists_isOpen_mem_fixedField₂ (z : T.KK) : ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V' := by
  obtain ⟨N, hN, hz⟩ := exists_open_subgroup_fixing₂ T z
  exact ⟨N, hN, hz⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

theorem proP_galoisGroup_fixedField (hV : IsOpen (V : Set X.F)) : ProP p (T.KK ≃ₐ[T.M V] T.KK) := by
  intro N hN _
  have hU : IsOpen ((N.comap (splitToGaloisGroup T V) : Subgroup ↥(T.D ⊓ V)) : Set ↥(T.D ⊓ V)) :=
    hN.preimage (continuous_splitToGaloisGroup T V)
  rw [← Subgroup.index_comap_of_surjective N (splitToGaloisGroup_surjective T V hV)]
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have h1 : (1 : X.F) ∈ W := by
    have : (1 : ↥(T.D ⊓ V)) ∈ Subtype.val ⁻¹' W := by
      rw [hWU]; exact (N.comap (splitToGaloisGroup T V)).one_mem
    exact this
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  have hle : N'.toSubgroup.subgroupOf (T.D ⊓ V) ≤ N.comap (splitToGaloisGroup T V) := by
    intro x hx
    have : x ∈ Subtype.val ⁻¹' W := hN' (Subgroup.mem_subgroupOf.mp hx)
    rw [hWU] at this; exact this
  obtain ⟨n, hn⟩ := (ga_proPGroup (p := p) (X := X)) N'.toSubgroup N'.isOpen' (inferInstance : (N'.toSubgroup).Normal)
  have hd : (N.comap (splitToGaloisGroup T V)).index ∣ p ^ n := by
    refine (Subgroup.index_dvd_of_le hle).trans ?_
    rw [← hn]
    exact Subgroup.relIndex_dvd_index_of_normal (H := N'.toSubgroup) (K := T.D ⊓ V)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  exact ⟨m, hm⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)
instance ga_tower : IsScalarTower (Qb p) (T.M V) T.KK :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem place_comap_fixedField_ne_top₃ (O : Place (Qb p) T.KK) : O.1.comap (algebraMap (T.M V) T.KK) ≠ ⊤ := by
  intro htop
  apply O.2.2
  rw [eq_top_iff]
  intro z _
  have hall : ∀ c : T.M V, algebraMap (T.M V) T.KK c ∈ O.1 := fun c => by
    have : c ∈ O.1.comap (algebraMap (T.M V) T.KK) := by rw [htop]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨P, hPm, hPz⟩ := (normal_over_fixedField T V).isIntegral z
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

def splitPlaceBelow (O : Place (Qb p) T.KK) : Place (Qb p) (T.M V) :=
  ⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact O.2.1 c,
    place_comap_fixedField_ne_top₃ T V O⟩

theorem splitPlaceBelow_val (O : Place (Qb p) T.KK) : (splitPlaceBelow T V O).1 = O.1.comap (algebraMap (T.M V) T.KK) := rfl

theorem parameter_of_isUnif_splitPlaceBelow (O : Place (Qb p) T.KK) {t : T.M V} (ht : IsUnif (splitPlaceBelow T V O) t) : T.Par V O (t : T.KK) := by
  obtain ⟨h0, h1, h2⟩ := ht
  refine ⟨t.2, fun h => h0 (Subtype.ext h), (comap_valuation_lt_one_iff₆ _ O.1 t).mp h1, fun z hz hzv => ?_⟩
  have h3 := h2 ⟨z, hz⟩ ((comap_valuation_lt_one_iff₆ (algebraMap (T.M V) T.KK) O.1 ⟨z, hz⟩).mpr hzv)
  exact (comap_valuation_le_iff₅ (algebraMap (T.M V) T.KK) O.1 h0).mp h3

theorem exists_isUnif_splitPlaceBelow_parameter (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ t : T.M V, IsUnif (splitPlaceBelow T V O) t ∧ T.Par V O (t : T.KK) := by
  have := finiteDimensional_fixedField_of_isOpen₅ T hV
  obtain ⟨t, ht⟩ := exists_isUnif_thm (splitPlaceBelow T V O)
  exact ⟨t, ht, parameter_of_isUnif_splitPlaceBelow T V O ht⟩

theorem valuation_eq_of_parameter₂ {O : Place (Qb p) T.KK} {t t' : T.KK} (ht : T.Par V O t) (ht' : T.Par V O t') :
    O.1.valuation t = O.1.valuation t' :=
  le_antisymm (ht'.2.2.2 t ht.1 ht.2.2.1) (ht.2.2.2 t' ht'.1 ht'.2.2.1)

theorem place_trace_eq_iff_conjugate (hV : IsOpen (V : Set X.F)) (O O' : Place (Qb p) T.KK) :
    (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.SplitTowerMapsPlace d O O' := by
  constructor
  · intro h
    have : IsGalois (T.M V) T.KK := isGalois_over_fixedField T V
    obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := T.M V) O.1 O'.1 fun x => h x x.2
    obtain ⟨d, rfl⟩ := splitToGaloisGroup_surjective T V hV δ
    refine ⟨d, d.2.2, d.2.1, fun z => ?_⟩
    rw [hδ z, splitToGaloisGroup_apply]
  · rintro ⟨d, hdV, hd, hm⟩ z hz
    rw [hm z, hz d ⟨hd, hdV⟩]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)
theorem mem_cyc_iff_splitToGaloisGroup_mem_closure_zpowers (hV : IsOpen (V : Set X.F)) (d : ↥(T.D ⊓ V)) (d' : X.F) :
    d' ∈ Cyc (d : X.F) ↔ ∃ e : ↥(T.D ⊓ V), (e : X.F) = d' ∧
      splitToGaloisGroup T V e ∈ closure (Subgroup.zpowers (splitToGaloisGroup T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
  have : IsGalois (T.M V) T.KK := isGalois_over_fixedField T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_geometric_inf_of_isOpen T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hce : Topology.IsClosedEmbedding (Subtype.val : ↥(T.D ⊓ V) → X.F) :=
    (ga_closedInf T V hV).isClosedEmbedding_subtypeVal
  have hφ : Topology.IsClosedEmbedding (splitToGaloisGroup T V) :=
    (continuous_splitToGaloisGroup T V).isClosedEmbedding (splitToGaloisGroup_injective T V)
  have e1 : ((Subgroup.zpowers (d : X.F) : Subgroup X.F) : Set X.F) =
      Subtype.val '' (Subgroup.zpowers d : Set ↥(T.D ⊓ V)) :=
    (image_zpowers_eq_zpowers_map (T.D ⊓ V).subtype d).symm
  have e2 := image_zpowers_eq_zpowers_map (splitToGaloisGroup T V) d
  unfold Cyc
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, e1, hce.closure_image_eq, ← e2,
    hφ.closure_image_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, rfl, ⟨e, he, rfl⟩⟩
  · rintro ⟨e, rfl, ⟨e', he', hee⟩⟩
    exact ⟨e, (splitToGaloisGroup_injective T V hee) ▸ he', rfl⟩

theorem exists_closure_zpowers_eq_place_stabiliser (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ d : ↥(T.D ⊓ V), T.Gen V O d ∧
      ∀ σ : T.KK ≃ₐ[T.M V] T.KK, σ ∈ closure (Subgroup.zpowers (splitToGaloisGroup T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) ↔
        ∀ z : T.KK, z ∈ O.1 ↔ σ z ∈ O.1 := by
  have := finiteDimensional_fixedField_of_isOpen₅ T hV
  have := isGalois_over_fixedField T V
  obtain ⟨t, ht, hpar⟩ := exists_isUnif_splitPlaceBelow_parameter T V hV O
  obtain ⟨νg, hν1, hν2⟩ := placeStabiliserProP_holds (Qb p) (T.M V) p T.KK (algClosureRootOfUnity p) O.1 (splitPlaceBelow T V O) t
    (proP_galoisGroup_fixedField T V hV) (fun a => ⟨epsK_isPrimitiveRoot p a, epsK_succ_pow p a⟩) rfl ht
  obtain ⟨d, rfl⟩ := splitToGaloisGroup_surjective T V hV νg
  refine ⟨d, ⟨fun d' => ?_, fun t' s k ht' hs => ?_⟩, hν1⟩
  · rw [mem_cyc_iff_splitToGaloisGroup_mem_closure_zpowers T V hV]
    constructor
    · rintro ⟨e, rfl, he⟩
      refine ⟨e.2.2, e.2.1, fun z => ?_⟩
      rw [(hν1 _).mp he z, splitToGaloisGroup_apply]
    · rintro ⟨hdV, hdD, hm⟩
      refine ⟨⟨d', hdD, hdV⟩, rfl, (hν1 _).mpr fun z => ?_⟩
      rw [splitToGaloisGroup_apply]; exact hm z
  · rw [valuation_eq_of_parameter₂ T V ht' hpar] at hs
    have := hν2 s k hs
    rwa [splitToGaloisGroup_apply] at this

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)
theorem finrank_galois_intermediateField_eq_prime_pow (hV : IsOpen (V : Set X.F)) (E : IntermediateField (T.M V) T.KK)
    [FiniteDimensional (T.M V) E] [IsGalois (T.M V) E] : ∃ n, Module.finrank (T.M V) E = p ^ n := by
  have := isGalois_over_fixedField T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  exact proP_galoisGroup_fixedField T V hV _ (IntermediateField.fixingSubgroup_isOpen E)
    ((InfiniteGalois.normal_iff_isGalois E).mpr inferInstance)

theorem generator_mem_and_stabilises_place₂ {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) :
    ν ∈ T.D ⊓ V ∧ ∀ z, z ∈ O.1 ↔ T.a ν z ∈ O.1 := by
  obtain ⟨hv, hd, hm⟩ := (h.1 ν).mp (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))
  exact ⟨⟨hd, hv⟩, hm⟩

theorem place_generator_unique₂ (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) {ν1 ν2 : X.F}
    (h1 : T.Gen V O ν1) (h2 : T.Gen V O ν2) : ν1 = ν2 := by
  have := finiteDimensional_fixedField_of_isOpen₅ T hV
  have := isGalois_over_fixedField T V
  obtain ⟨t, ht, hpar⟩ := exists_isUnif_splitPlaceBelow_parameter T V hV O
  obtain ⟨m1, s1⟩ := generator_mem_and_stabilises_place₂ T V h1
  obtain ⟨m2, s2⟩ := generator_mem_and_stabilises_place₂ T V h2
  set σ1 := splitToGaloisGroup T V ⟨ν1, m1⟩
  set σ2 := splitToGaloisGroup T V ⟨ν2, m2⟩
  have hk : ∀ c : Qb p, algebraMap (Qb p) T.KK c ∈ O.1 := O.2.1
  have hst1 : stabilisesValuationRing O.1 σ1 := fun z => by rw [splitToGaloisGroup_apply]; exact s1 z
  have hst2 : stabilisesValuationRing O.1 σ2 := fun z => by rw [splitToGaloisGroup_apply]; exact s2 z
  have hfix : ∀ z, (σ1⁻¹ * σ2) z = z := by
    intro z
    let E := FiniteGaloisIntermediateField.adjoin (T.M V) {z}
    obtain ⟨s, e, -, hs0, -, hediv, hval, -, -, -, hf, -⟩ :=
      stabiliser_action_finite_level (O := O.1) (V := splitPlaceBelow T V O) rfl ht E.toIntermediateField
    obtain ⟨n, hn⟩ := finrank_galois_intermediateField_eq_prime_pow T V hV E.toIntermediateField
    rw [hn] at hediv
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hediv
    have a1 : actsByConstant O.1 σ1 s (algClosureRootOfUnity p a) := by
      have := h1.2 _ s a hpar hval.symm
      unfold actsByConstant congruentToConstant; rwa [splitToGaloisGroup_apply]
    have a2 : actsByConstant O.1 σ2 s (algClosureRootOfUnity p a) := by
      have := h2.2 _ s a hpar hval.symm
      unfold actsByConstant congruentToConstant; rwa [splitToGaloisGroup_apply]
    have a3 := acts_comp hk (stabilisesValuationRing_inv hst1) hs0 (actsByConstant_inv hk hst1 hs0 (epsK_ne_zero p a) a1) a2
    rw [inv_mul_cancel₀ (epsK_ne_zero p a)] at a3
    exact hf _ (stabilisesValuationRing_mul (stabilisesValuationRing_inv hst1) hst2) a3 z
      (FiniteGaloisIntermediateField.subset_adjoin (T.M V) {z} rfl)
  have e : σ1 = σ2 := by
    have : σ1⁻¹ * σ2 = 1 := AlgEquiv.ext hfix
    exact (inv_mul_eq_one.mp this)
  exact congrArg Subtype.val (splitToGaloisGroup_injective T V e)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A)
theorem embedding_const_mem_baseSubfield {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (c : Qb p) :
    io (algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.FF := by
  rw [← IsScalarTower.algebraMap_apply, hio]
  exact mem_gaussField_of_mem_constants G ((G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)

theorem isAlgebraicOverSubfield_embedding_of_isAlgebraic₂ {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) {z : T.KK} (hz : IsAlgebraic (RatFunc (Qb p)) z) : isAlgebraicOverSubfield G.FF (io z) := by
  let K1 : IntermediateField G.FF G.CC := IntermediateField.adjoin G.FF {io T.x}
  have hix : IsIntegral G.FF (io T.x) := isAlgebraicOverSubfield_iff_isIntegral.mp hx
  have : FiniteDimensional G.FF K1 := IntermediateField.adjoin.finiteDimensional hix
  let ψ0 : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hψ : ∀ r, ψ0 r ∈ K1.toSubfield := ratFunc_map_mem_subfield_of_const_of_X ψ0 K1.toSubfield
    (fun c => K1.algebraMap_mem ⟨_, embedding_const_mem_baseSubfield T G io hio c⟩)
    (IntermediateField.mem_adjoin_simple_self G.FF (io T.x))
  let ψ : RatFunc (Qb p) →+* K1 := ψ0.codRestrict K1 hψ
  obtain ⟨P, hP0, hPz⟩ := hz
  have hQ0 : P.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr hP0
  have hQz : aeval (io z) (P.map ψ) = 0 := by
    rw [aeval_def, eval₂_map]
    have e : (algebraMap K1 G.CC).comp ψ = io.comp (algebraMap (RatFunc (Qb p)) T.KK) := rfl
    rw [e, ← Polynomial.hom_eval₂, ← aeval_def, hPz, map_zero]
  have hi1 : IsIntegral K1 (io z) := (IsAlgebraic.isIntegral ⟨_, hQ0, hQz⟩)
  exact isAlgebraicOverSubfield_iff_isIntegral.mpr (isIntegral_trans (R := G.FF) (A := K1) _ hi1)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)
theorem aut_embedding_mem_range_of_fixes {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (hσ : ∀ c : T.M V, σ (io c) = io c) (z : T.KK) : σ (io z) ∈ io.range := by
  have hn := normal_over_fixedField T V
  set P0 := minpoly (T.M V) z
  have hP0 : P0 ≠ 0 := minpoly.ne_zero (hn.isIntegral z)
  set P1 := P0.map (algebraMap (T.M V) T.KK)
  have hsp : P1.Splits := hn.splits z
  have hP1 : P1 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (T.M V) T.KK).injective).mpr hP0
  refine hsp.mem_range_of_isRoot hP1 ?_
  set Q := P1.map io
  have hQσ : Q.map (σ : G.CC →+* G.CC) = Q := by
    show ((P0.map (algebraMap (T.M V) T.KK)).map io).map (σ : G.CC →+* G.CC) =
      (P0.map (algebraMap (T.M V) T.KK)).map io
    rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun c => hσ c
  have hQ : Q.eval (io z) = 0 := by
    rw [eval_map, Polynomial.eval₂_at_apply, eval_map, ← aeval_def, minpoly.aeval, map_zero]
  show Q.eval ((σ : G.CC →+* G.CC) (io z)) = 0
  rw [← hQσ, eval_map, Polynomial.eval₂_at_apply, hQ, map_zero]

theorem exists_mem_inf_map_eq_action_key (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (hσ : ∀ c : T.M V, σ (io c) = io c) : ∃ d, d ∈ T.D ⊓ V ∧ ∀ z, σ (io z) = io (T.a d z) := by
  have hr := aut_embedding_mem_range_of_fixes T V G io σ hσ
  choose f hf using hr
  have inj := io.injective
  let g : T.KK →ₐ[T.M V] T.KK :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf])
      commutes' := fun c => inj (by rw [hf]; exact hσ c) }
  have : Algebra.IsAlgebraic (T.M V) T.KK := (normal_over_fixedField T V).toIsAlgebraic
  let γ := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  obtain ⟨d, ⟨hd, hγ⟩, -⟩ := existsUnique_geometric_eq_algEquiv T V hV γ
  refine ⟨d, hd, fun z => ?_⟩
  rw [← hγ z, ← hf z]
  rfl

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)
theorem exists_eventually_aut_embedding_eq (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) :
    ∃ q : G.De → X.F, G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z) := by
  classical
  have := finiteDimensional_fixedField_of_isOpen₅ T hV
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc (Qb p)) (M := T.M V)
  let S : Finset G.CC := insert (io T.x) (Finset.univ.image fun i => io (b i : T.KK))
  have hS : finsetAlgebraicOver G.FF S := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact isAlgebraicOverSubfield_embedding_of_isAlgebraic₂ T G io hio hx
        ((IntermediateField.isAlgebraic_iff).mp (Algebra.IsAlgebraic.isAlgebraic (b i)))
  have hfixM : ∀ σ : G.De, (∀ s ∈ S, σ.1 s = s) → ∀ c : T.M V, σ.1 (io c) = io c := by
    intro σ hσ
    have hR : ∀ r : RatFunc (Qb p), σ.1 (io (algebraMap _ T.KK r)) = io (algebraMap _ T.KK r) := fun r =>
      ratFunc_map_mem_subfield_of_const_of_X (io.comp (algebraMap (RatFunc (Qb p)) T.KK))
        (RingHom.eqLocusField (σ.1 : G.CC →+* G.CC) (RingHom.id G.CC))
        (fun c => σ.2.2 _ (embedding_const_mem_baseSubfield T G io hio c)) (hσ _ (Finset.mem_insert_self _ _)) r
    let P : Submodule (RatFunc (Qb p)) (T.M V) :=
      { carrier := {y | σ.1 (io y) = io y}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq, IntermediateField.coe_add, map_add] at *
          rw [ha, hb]
        zero_mem' := by simp
        smul_mem' := fun r y hy => by
          simp only [Set.mem_setOf_eq] at *
          rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, map_mul, hy, hR] }
    have hle : Submodule.span (RatFunc (Qb p)) (Set.range b) ≤ P := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hσ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    intro c
    exact hle (hb ▸ Submodule.mem_top)
  have key := fun (σ : G.De) hσ => exists_mem_inf_map_eq_action_key T V hV G io σ.1 (hfixM σ hσ)
  refine ⟨fun σ => if h : (∀ s ∈ S, σ.1 s = s) then (key σ h).choose else 1, S, hS, fun σ hσ => ?_⟩
  simp only [dif_pos hσ]
  exact (key σ hσ).choose_spec

variable (p)
theorem gal_main : GaloisTheoryStatement p := by
  intro X A T V hV
  have := finiteDimensional_fixedField_of_isOpen₅ T hV
  refine ⟨finiteDimensional_fixedField_of_isOpen₅ T hV, isGalois_over_fixedField T V, existsUnique_geometric_eq_algEquiv T V hV, fun V' hV' h => finrank_fixedField_eq_relIndex_mul₃ T hV V' hV' h, exists_isOpen_mem_fixedField₂ T,
    fun O => ?_, fun O O' => place_trace_eq_iff_conjugate T V hV O O', fun n G io hio hx => exists_eventually_aut_embedding_eq T V hV G io hio hx⟩
  obtain ⟨t, -, ht⟩ := exists_isUnif_splitPlaceBelow_parameter T V hV O
  obtain ⟨d, hd, -⟩ := exists_closure_zpowers_eq_place_stabiliser T V hV O
  exact ⟨⟨_, ht⟩, ⟨d, hd, fun ν hν => place_generator_unique₂ T V hV O hν hd⟩⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open Polynomial
noncomputable section
variable {K C : Type} [Field K] [Field C]
variable {f : K →+* C} {A : Subfield K} {δ : K → C}
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n)
variable {X : Base p} {A : Arith X} (T : Pre0 A)
theorem pn_towerIntegral (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨V, hV, hz⟩ := exists_isOpen_mem_fixedField₂ T z
  have := finiteDimensional_fixedField_of_isOpen₅ T hV
  exact (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : T.M V))).mp (IsIntegral.of_finite _ _)

theorem derivation_embedding_chain_rule₂ (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {D : Fin n → G.CC → G.CC} (hx : io T.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (z : T.KK) (hz : io z ∈ L) (k : Fin n) :
    D k (io z) = io (Dx z) * D k (io T.x) := by
  have h : IsDerivationAlong₂ io (L.comap io) fun a => D k (io a) - io (Dx a) * D k (io T.x) := by
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · have h1 : D k (io a + io b) = _ := (hD k).2.1 _ ha _ hb
      simp only [map_add, h1]; ring
    · have h1 : D k (io a * io b) = _ := (hD k).2.2.1 _ ha _ hb
      simp only [map_mul, h1, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hR : ∀ r : RatFunc (Qb p), algebraMap (RatFunc (Qb p)) T.KK r ∈ derivationAlongKernel h := by
    refine ratFunc_map_mem_subfield_of_const_of_X _ _ (fun c => ?_) ⟨hx, ?_⟩
    · rw [← IsScalarTower.algebraMap_apply]
      have hc : io (algebraMap (Qb p) T.KK c) ∈ G.C' := by rw [hio]; exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
      refine ⟨gaussField_le_of_genOver₂ G hL (mem_gaussField_of_mem_constants G hc), ?_⟩
      have h1 : D k (io (algebraMap (Qb p) T.KK c)) = 0 := (hD k).2.2.2.1 _ hc
      simp only [h1, Derivation.map_algebraMap, map_zero, zero_mul, sub_self]
    · show D k (io T.x) - io (Dx T.x) * D k (io T.x) = 0
      rw [hDx, map_one, one_mul, sub_self]
  exact sub_eq_zero.mp (derivationAlong_eq_zero_of_isIntegral h hR hz (pn_towerIntegral T z))

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n)
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
variable {k k' F Ω : Type} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k]
  [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Field Ω]
variable [Algebra k F] [IsScalarTower k (RatFunc k) F]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n) {X : Base p} {A : Arith X} (T : Pre0 A)
theorem exists_isOpen_forall_mem_fixedField₂ {m : ℕ} (g : Fin m → T.KK) : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ ∀ i, g i ∈ T.M V := by
  obtain ⟨N, hN, h⟩ := ga_fixOpenSubgroup T g
  exact ⟨N, hN, fun i d hd => h d hd i⟩

theorem coeff_eq_zero_of_sum_embedding_eq_zero (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (hx : io T.x ∉ G.C')
    (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) (hg : LinearIndependent (Qb p) g)
    (h : ∑ i, G.io (a i) * io (g i) = 0) : a = 0 := by
  obtain ⟨V, hV, hgV⟩ := exists_isOpen_forall_mem_fixedField₂ T g
  have := finiteDimensional_fixedField_of_isOpen₅ T hV
  obtain ⟨j, hj, hjX⟩ := exists_ratFunc_ringHom_X_eq_of_not_mem_constants G hx
  refine coeff_eq_zero_of_linearIndependent_constExt₂ (k := Qb p) (F := T.M V) (io.comp (algebraMap (T.M V) T.KK)) j ?_ a (fun i => ⟨g i, hgV i⟩) ?_ ?_
  · refine AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.ratFunc_ringHom_ext₂ _ _ (fun c => ?_) ?_
    · rw [RingHom.comp_apply, ext_constExt_C, hj, ← hio, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
      rfl
    · rw [RingHom.comp_apply, constExt_padicComplex_X, hjX]
      rfl
  · exact LinearIndependent.of_comp (IsScalarTower.toAlgHom (Qb p) (T.M V) T.KK).toLinearMap hg
  · simp only [hj]
    exact h

theorem exists_embedding_coordinate_eq_theta : ∀ G : GaussField₂ p 1, ∃ io : T.KK →+* G.CC,
    (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧ io T.x = G.θ 0 := by
  intro G
  obtain ⟨j, hj, hjX⟩ := exists_ratFunc_ringHom_X_eq_of_not_mem_constants G (theta_not_mem_constants G 0)
  obtain ⟨io, hio⟩ := GaussFieldAbelConverse.Mx.exists_ringHom_extension_of_algebraic₂ (algebraMap (RatFunc (Qb p)) T.KK)
    (fun z => by
      obtain ⟨q, hq, hz⟩ := pn_towerIntegral T z
      exact ⟨q, hq.ne_zero, hz⟩) (j.comp (constExt (Qb p) ℂ_[p]))
  refine ⟨io, fun s => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK, hio, RingHom.comp_apply, ext_constExt_C, hj]
  · rw [Pre0.x, hio, RingHom.comp_apply, constExt_padicComplex_X, hjX]

variable (p)
theorem points_exist_of_nonempty_gaussField (hG : Nonempty (GaussField₂ p 1)) : Pnt_Cut p := by
  classical
  intro X A T
  refine ⟨fun V hV => ?_, fun n G io hio hx => ⟨coeff_eq_zero_of_sum_embedding_eq_zero G T io hio hx, fun L x0 F hL D hxL hD =>
    ⟨?_, fun B => ?_, fun L' x1 F' hL' D' hD' => isLogDerivations_apply_eq_of_mem G hL hL' hD hD', derivation_embedding_chain_rule₂ G T io hio hL hxL hD⟩⟩⟩
  · obtain ⟨G⟩ := hG
    obtain ⟨io, hio, hx⟩ := exists_embedding_coordinate_eq_theta T G
    have hF : io T.x ∈ G.FF := hx ▸ theta_mem_gaussField₄ G 0
    obtain ⟨q, hq⟩ := exists_eventually_aut_embedding_eq T V hV G io hio (isAlgebraicOverSubfield_of_mem hF)
    obtain ⟨D, hD⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext (genOver_gaussField_self G))
    exact ⟨1, G, io, q, _, _, _, genOver_gaussField_self G, D, hio, hx ▸ theta_not_mem_constants G 0, hF, hD, hq⟩
  · by_contra h
    exact hx (GaussFieldAbelConverse.Ch.derivation_kernel_constants p G.CC (G.ext hL) D hD _ hxL fun k => by_contra fun hk => h ⟨k, hk⟩)
  · obtain ⟨L', x1, F', hL', hS⟩ := exists_genOver_forall_mem_of_isAlgebraic G (insert x0 (B.image io)) (fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact isAlgebraicOverSubfield_iff_isIntegral.mpr (GaussFieldAbelConverse.KummerKrasner.isIntegral_of_genOver hL)
      · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hs
        exact isAlgebraicOverSubfield_embedding_of_isAlgebraic₂ T G io hio (isAlgebraicOverSubfield_of_genOver₃ G hL hxL) (pn_towerIntegral T z).isAlgebraic)
    have hle : L ≤ L' := by
      rw [hL.2.2.2.2, Subfield.closure_le]
      rintro a (ha | rfl)
      · exact gaussField_le_of_genOver₂ G hL' ha
      · exact hS _ (Finset.mem_insert_self _ _)
    obtain ⟨D', hD'⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext hL')
    exact ⟨L', x1, F', hL', D', hle, fun z hz => hS _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)),
      hD', fun k s hs => isLogDerivations_apply_eq_of_mem G hL hL' hD hD' k s hs (hle hs)⟩

theorem points_exist_of_gaussField_existence (hE : GenusZeroDataExist p) : Pnt_Cut p := points_exist_of_nonempty_gaussField p (hE.2.1 1)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end
