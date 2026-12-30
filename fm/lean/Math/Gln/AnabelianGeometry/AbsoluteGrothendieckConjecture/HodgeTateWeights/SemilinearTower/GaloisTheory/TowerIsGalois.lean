import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.FiniteOrbitsNormal

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

def infSubgroupInclusion₂ : ↥(T.D ⊓ V) →* T.E where
  toFun d := ⟨SemidirectProduct.inl d.1, d.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' d d' := Subtype.ext (map_mul _ _ _)

def infSubgroupTowerAction : ↥(T.D ⊓ V) →* RingAut T.KK := T.act.comp (infSubgroupInclusion₂ T V)

theorem infSubgroupTowerAction_apply (d : ↥(T.D ⊓ V)) (z : T.KK) : infSubgroupTowerAction T V d z = T.a d z :=
  (galoisTowerAction_eq_act_of_inl_mem T d.2.1 z).symm

theorem finite_orbit_infSubgroupTowerAction (z : T.KK) : (Set.range fun d : ↥(T.D ⊓ V) => infSubgroupTowerAction T V d z).Finite := by
  classical
  obtain ⟨N, hN, hz⟩ := exists_isOpen_subgroup_towerAction_apply_eq T z
  have : Finite (X.F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun q : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V) =>
    infSubgroupTowerAction T V (Quotient.out q) z)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(d : ↥(T.D ⊓ V) ⧸ N.subgroupOf (T.D ⊓ V)), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (T.D ⊓ V)) d
  show infSubgroupTowerAction T V (Quotient.out (QuotientGroup.mk d)) z = _
  rw [hh, map_mul, RingAut.mul_apply]
  congr 1
  rw [infSubgroupTowerAction_apply]
  exact hz _ ⟨(h : ↥(T.D ⊓ V)).2.1, Subgroup.mem_subgroupOf.mp h.2⟩

theorem mem_range_algebraMap_of_forall_infSubgroup_fixed (z : T.KK) (h : ∀ d : ↥(T.D ⊓ V), infSubgroupTowerAction T V d z = z) :
    z ∈ Set.range (algebraMap (T.M V) T.KK) :=
  ⟨⟨z, fun d hd => by rw [← infSubgroupTowerAction_apply T V ⟨d, hd⟩]; exact h _⟩, rfl⟩

instance instCharZeroTowerField : CharZero T.KK :=
  charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective

theorem normal_tower_over_fixedField₃ : Normal (T.M V) T.KK := normal_of_finite_orbits (infSubgroupTowerAction T V) (finite_orbit_infSubgroupTowerAction T V) (mem_range_algebraMap_of_forall_infSubgroup_fixed T V)

theorem isGalois_tower_over_fixedField₃ : IsGalois (T.M V) T.KK := by
  have hn := normal_tower_over_fixedField₃ T V
  have : CharZero (T.M V) := charZero_of_injective_algebraMap (algebraMap (RatFunc (Qb p)) (T.M V)).injective
  exact IsGalois.mk

def toTowerGaloisGroup : ↥(T.D ⊓ V) →* (T.KK ≃ₐ[T.M V] T.KK) where
  toFun d := AlgEquiv.ofRingEquiv (f := infSubgroupTowerAction T V d) (fun x => by
    rw [infSubgroupTowerAction_apply]; exact x.2 d.1 d.2)
  map_one' := by ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_one, AlgEquiv.one_apply]; rfl
  map_mul' d d' := by
    ext z; simp only [AlgEquiv.ofRingEquiv_apply, map_mul, AlgEquiv.mul_apply]; rfl

theorem toTowerGaloisGroup_apply (d : ↥(T.D ⊓ V)) (z : T.KK) : toTowerGaloisGroup T V d z = T.a d z :=
  infSubgroupTowerAction_apply T V d z

theorem toTowerGaloisGroup_injective : Function.Injective (toTowerGaloisGroup T V) := by
  intro d d' h
  apply Subtype.ext
  refine galoisTowerAction_faithful T d.2.1 d'.2.1 fun z => ?_
  rw [← toTowerGaloisGroup_apply, ← toTowerGaloisGroup_apply, h]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
