import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Normality

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

def infSubgroupInclusion : ↥(T.D ⊓ V) →* T.E where
  toFun d := ⟨SemidirectProduct.inl d.1, d.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' d d' := Subtype.ext (map_mul _ _ _)

def infSubgroupRingAction₂ : ↥(T.D ⊓ V) →* RingAut T.KK := T.act.comp (infSubgroupInclusion T V)

theorem infSubgroupRingAction_apply₂ (d : ↥(T.D ⊓ V)) (z : T.KK) : infSubgroupRingAction₂ T V d z = T.a d z :=
  (towerAction_eq_act_of_inl_mem₃ T d.2.1 z).symm

theorem finite_orbit_infSubgroupRingAction₂ (z : T.KK) : (Set.range fun d : ↥(T.D ⊓ V) => infSubgroupRingAction₂ T V d z).Finite := by
  classical
  obtain ⟨N, hN, hz⟩ := exists_open_forall_towerAction_eq_self T z
  have : Finite (X.F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun q : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V) =>
    infSubgroupRingAction₂ T V (Quotient.out q) z)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(d : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (T.D ⊓ V)) d
  show infSubgroupRingAction₂ T V (Quotient.out (QuotientGroup.mk d)) z = _
  rw [hh, map_mul, RingAut.mul_apply]
  congr 1
  rw [infSubgroupRingAction_apply₂]
  exact hz _ ⟨(h : ↥(T.D ⊓ V)).2.1, Subgroup.mem_subgroupOf.mp h.2⟩

theorem mem_range_algebraMap_of_infSubgroupRingAction_fixed (z : T.KK) (h : ∀ d : ↥(T.D ⊓ V), infSubgroupRingAction₂ T V d z = z) :
    z ∈ Set.range (algebraMap (T.M V) T.KK) :=
  ⟨⟨z, fun d hd => by rw [← infSubgroupRingAction_apply₂ T V ⟨d, hd⟩]; exact h _⟩, rfl⟩

instance instCharZeroTowerField : CharZero T.KK :=
  charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective

theorem normal_fixedField_tower : Normal (T.M V) T.KK := normal_of_finite_orbits_of_fixed_mem_range (infSubgroupRingAction₂ T V) (finite_orbit_infSubgroupRingAction₂ T V) (mem_range_algebraMap_of_infSubgroupRingAction_fixed T V)

theorem isGalois_fixedField_tower : IsGalois (T.M V) T.KK := by
  have hn := normal_fixedField_tower T V
  have : CharZero (T.M V) := charZero_of_injective_algebraMap (algebraMap (RatFunc (Qb p)) (T.M V)).injective
  exact IsGalois.mk

def towerGaloisHom : ↥(T.D ⊓ V) →* (T.KK ≃ₐ[T.M V] T.KK) where
  toFun d := AlgEquiv.ofRingEquiv (f := infSubgroupRingAction₂ T V d) (fun x => by
    rw [infSubgroupRingAction_apply₂]; exact x.2 d.1 d.2)
  map_one' := by ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_one, AlgEquiv.one_apply]; rfl
  map_mul' d d' := by
    ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_mul, AlgEquiv.mul_apply]; rfl

theorem towerGaloisHom_apply (d : ↥(T.D ⊓ V)) (z : T.KK) : towerGaloisHom T V d z = T.a d z :=
  infSubgroupRingAction_apply₂ T V d z

theorem towerGaloisHom_injective : Function.Injective (towerGaloisHom T V) := by
  intro d d' h
  apply Subtype.ext
  refine towerAction_faithful₂ T d.2.1 d'.2.1 fun z => ?_
  rw [← towerGaloisHom_apply, ← towerGaloisHom_apply, h]

end
end AbsoluteGrothendieck.CrossedProductTowers.GA
