import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerIsGalois
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerAction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

def infSubgroupInclusion₂AtEveryPrime : ↥(T.D ⊓ V) →* T.E where
  toFun d := ⟨SemidirectProduct.inl d.1, d.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' d d' := Subtype.ext (map_mul _ _ _)

def infSubgroupTowerActionAtEveryPrime : ↥(T.D ⊓ V) →* RingAut T.KK := T.act.comp (infSubgroupInclusion₂AtEveryPrime T V)

theorem infSubgroupTowerAction_apply_atEveryPrime (d : ↥(T.D ⊓ V)) (z : T.KK) : infSubgroupTowerActionAtEveryPrime T V d z = T.a d z :=
  (galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T d.2.1 z).symm

theorem finite_orbit_infSubgroupTowerAction_atEveryPrime (z : T.KK) : (Set.range fun d : ↥(T.D ⊓ V) => infSubgroupTowerActionAtEveryPrime T V d z).Finite := by
  classical
  obtain ⟨N, hN, hz⟩ := exists_isOpen_subgroup_towerAction_apply_eq_atEveryPrime T z
  have : Finite (X.F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun q : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V) =>
    infSubgroupTowerActionAtEveryPrime T V (Quotient.out q) z)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(d : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (T.D ⊓ V)) d
  show infSubgroupTowerActionAtEveryPrime T V (Quotient.out (QuotientGroup.mk d)) z = _
  rw [hh, map_mul, RingAut.mul_apply]
  congr 1
  rw [infSubgroupTowerAction_apply_atEveryPrime]
  exact hz _ ⟨(h : ↥(T.D ⊓ V)).2.1, Subgroup.mem_subgroupOf.mp h.2⟩

theorem mem_range_algebraMap_of_forall_infSubgroup_fixed_atEveryPrime (z : T.KK) (h : ∀ d : ↥(T.D ⊓ V), infSubgroupTowerActionAtEveryPrime T V d z = z) :
    z ∈ Set.range (algebraMap (T.M V) T.KK) :=
  ⟨⟨z, fun d hd => by rw [← infSubgroupTowerAction_apply_atEveryPrime T V ⟨d, hd⟩]; exact h _⟩, rfl⟩

instance instCharZeroTowerFieldAtEveryPrime : CharZero T.KK :=
  charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective

theorem normal_tower_over_fixedField₃_atEveryPrime : Normal (T.M V) T.KK := normal_of_finite_orbits (infSubgroupTowerActionAtEveryPrime T V) (finite_orbit_infSubgroupTowerAction_atEveryPrime T V) (mem_range_algebraMap_of_forall_infSubgroup_fixed_atEveryPrime T V)

theorem isGalois_tower_over_fixedField₃_atEveryPrime : IsGalois (T.M V) T.KK := by
  have hn := normal_tower_over_fixedField₃_atEveryPrime T V
  have : CharZero (T.M V) := charZero_of_injective_algebraMap (algebraMap (RatFunc (Qb p)) (T.M V)).injective
  exact IsGalois.mk

def toTowerGaloisGroupAtEveryPrime : ↥(T.D ⊓ V) →* (T.KK ≃ₐ[T.M V] T.KK) where
  toFun d := AlgEquiv.ofRingEquiv (f := infSubgroupTowerActionAtEveryPrime T V d) (fun x => by
    rw [infSubgroupTowerAction_apply_atEveryPrime]; exact x.2 d.1 d.2)
  map_one' := by ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_one, AlgEquiv.one_apply]; rfl
  map_mul' d d' := by
    ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_mul, AlgEquiv.mul_apply]; rfl

theorem toTowerGaloisGroup_apply_atEveryPrime (d : ↥(T.D ⊓ V)) (z : T.KK) : toTowerGaloisGroupAtEveryPrime T V d z = T.a d z :=
  infSubgroupTowerAction_apply_atEveryPrime T V d z

theorem toTowerGaloisGroup_injective_atEveryPrime : Function.Injective (toTowerGaloisGroupAtEveryPrime T V) := by
  intro d d' h
  apply Subtype.ext
  refine galoisTowerAction_faithful_atEveryPrime T d.2.1 d'.2.1 fun z => ?_
  rw [← toTowerGaloisGroup_apply_atEveryPrime, ← toTowerGaloisGroup_apply_atEveryPrime, h]

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
