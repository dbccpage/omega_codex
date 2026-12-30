import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaloisExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Basic

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

def infSubgroupInclusionAtEveryPrime : ↥(T.D ⊓ V) →* T.E where
  toFun d := ⟨SemidirectProduct.inl d.1, d.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' d d' := Subtype.ext (map_mul _ _ _)

def infSubgroupRingAction₂AtEveryPrime : ↥(T.D ⊓ V) →* RingAut T.KK := T.act.comp (infSubgroupInclusionAtEveryPrime T V)

theorem infSubgroupRingAction_apply₂_atEveryPrime (d : ↥(T.D ⊓ V)) (z : T.KK) : infSubgroupRingAction₂AtEveryPrime T V d z = T.a d z :=
  (towerAction_eq_act_of_inl_mem₃_atEveryPrime T d.2.1 z).symm

theorem finite_orbit_infSubgroupRingAction₂_atEveryPrime (z : T.KK) : (Set.range fun d : ↥(T.D ⊓ V) => infSubgroupRingAction₂AtEveryPrime T V d z).Finite := by
  classical
  obtain ⟨N, hN, hz⟩ := exists_open_forall_towerAction_eq_self_atEveryPrime T z
  have : Finite (X.F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun q : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V) =>
    infSubgroupRingAction₂AtEveryPrime T V (Quotient.out q) z)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(d : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (T.D ⊓ V)) d
  show infSubgroupRingAction₂AtEveryPrime T V (Quotient.out (QuotientGroup.mk d)) z = _
  rw [hh, map_mul, RingAut.mul_apply]
  congr 1
  rw [infSubgroupRingAction_apply₂_atEveryPrime]
  exact hz _ ⟨(h : ↥(T.D ⊓ V)).2.1, Subgroup.mem_subgroupOf.mp h.2⟩

theorem mem_range_algebraMap_of_infSubgroupRingAction_fixed_atEveryPrime (z : T.KK) (h : ∀ d : ↥(T.D ⊓ V), infSubgroupRingAction₂AtEveryPrime T V d z = z) :
    z ∈ Set.range (algebraMap (T.M V) T.KK) :=
  ⟨⟨z, fun d hd => by rw [← infSubgroupRingAction_apply₂_atEveryPrime T V ⟨d, hd⟩]; exact h _⟩, rfl⟩

instance instCharZeroTowerFieldAtEveryPrime : CharZero T.KK :=
  charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective

theorem normal_fixedField_tower_atEveryPrime : Normal (T.M V) T.KK := normal_of_finite_orbits_of_fixed_mem_range (infSubgroupRingAction₂AtEveryPrime T V) (finite_orbit_infSubgroupRingAction₂_atEveryPrime T V) (mem_range_algebraMap_of_infSubgroupRingAction_fixed_atEveryPrime T V)

theorem isGalois_fixedField_tower_atEveryPrime : IsGalois (T.M V) T.KK := by
  have hn := normal_fixedField_tower_atEveryPrime T V
  have : CharZero (T.M V) := charZero_of_injective_algebraMap (algebraMap (RatFunc (Qb p)) (T.M V)).injective
  exact IsGalois.mk

def towerGaloisHomAtEveryPrime : ↥(T.D ⊓ V) →* (T.KK ≃ₐ[T.M V] T.KK) where
  toFun d := AlgEquiv.ofRingEquiv (f := infSubgroupRingAction₂AtEveryPrime T V d) (fun x => by
    rw [infSubgroupRingAction_apply₂_atEveryPrime]; exact x.2 d.1 d.2)
  map_one' := by ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_one, AlgEquiv.one_apply]; rfl
  map_mul' d d' := by
    ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_mul, AlgEquiv.mul_apply]; rfl

theorem towerGaloisHom_apply_atEveryPrime (d : ↥(T.D ⊓ V)) (z : T.KK) : towerGaloisHomAtEveryPrime T V d z = T.a d z :=
  infSubgroupRingAction_apply₂_atEveryPrime T V d z

theorem towerGaloisHom_injective_atEveryPrime : Function.Injective (towerGaloisHomAtEveryPrime T V) := by
  intro d d' h
  apply Subtype.ext
  refine towerAction_faithful₂_atEveryPrime T d.2.1 d'.2.1 fun z => ?_
  rw [← towerGaloisHom_apply_atEveryPrime, ← towerGaloisHom_apply_atEveryPrime, h]

end

end AbsoluteGrothendieck.CrossedProductTowers.GA
