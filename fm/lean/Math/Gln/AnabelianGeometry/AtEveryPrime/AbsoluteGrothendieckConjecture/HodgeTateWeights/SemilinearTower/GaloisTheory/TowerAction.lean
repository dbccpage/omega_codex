import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem galoisTowerAction_eq_act_of_inl_mem_atEveryPrime {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := by
  simp only [Pre0AtEveryPrime.a, dif_pos h]

theorem galoisTowerAction_mul_atEveryPrime {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : SemidirectProduct.inl (d * d') ∈ T.E := T.D.mul_mem hd hd'
  rw [galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T h, galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T hd, galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T hd']
  have e : (⟨_, h⟩ : T.E) = ⟨_, hd⟩ * ⟨_, hd'⟩ := Subtype.ext (map_mul _ _ _)
  rw [e, map_mul]
  rfl

theorem galoisTowerAction_one_atEveryPrime (z : T.KK) : T.a 1 z = z := by
  have h : SemidirectProduct.inl (1 : X.F) ∈ T.E := T.D.one_mem
  rw [galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T h]
  have e : (⟨_, h⟩ : T.E) = 1 := Subtype.ext (map_one _)
  rw [e, map_one]
  rfl

theorem galoisTowerAction_algebraMap_ratFunc_atEveryPrime {d : X.F} (hd : d ∈ T.D) (r : RatFunc (Qb p)) :
    T.a d (algebraMap (RatFunc (Qb p)) T.KK r) = algebraMap (RatFunc (Qb p)) T.KK r := by
  rw [galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T hd]
  exact T.fixX ⟨_, hd⟩ (SemidirectProduct.right_inl d) r

theorem galoisTowerAction_algebraMap_const_atEveryPrime {d : X.F} (hd : d ∈ T.D) (s : Qb p) :
    T.a d (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
  exact galoisTowerAction_algebraMap_ratFunc_atEveryPrime T hd _

theorem galoisTowerAction_faithful_atEveryPrime {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) : d = d' := by
  have e : T.act ⟨_, hd⟩ = T.act ⟨_, hd'⟩ := by
    ext z
    rw [← galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T hd, ← galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T hd', h]
  have := congrArg Subtype.val (T.faith e)
  exact SemidirectProduct.inl_injective this

def towerActionRingEquiv₂AtEveryPrime {d : X.F} (hd : d ∈ T.D) : T.KK ≃+* T.KK := T.act ⟨_, hd⟩

theorem towerActionRingEquiv_apply₂_atEveryPrime {d : X.F} (hd : d ∈ T.D) (z : T.KK) : towerActionRingEquiv₂AtEveryPrime T hd z = T.a d z := (galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T hd z).symm

theorem exists_isOpen_subgroup_towerAction_apply_eq_atEveryPrime (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ T.D ⊓ N, T.a d z = z := by
  obtain ⟨N, U, hN, -, h⟩ := T.cont z
  refine ⟨N, hN, fun d hd => ?_⟩
  rw [galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T hd.1]
  refine h ⟨_, hd.1⟩ ?_ ?_
  · simpa using hd.2
  · simp only [SemidirectProduct.right_inl, OneMemClass.coe_one]
    exact U.one_mem

theorem tower_fixed_field_antitone_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) {z : T.KK} (hz : z ∈ T.M V) : z ∈ T.M V' :=
  fun d hd => hz d ⟨hd.1, h hd.2⟩

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
