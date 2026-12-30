import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem towerAction_eq_act_of_inl_mem₃_atEveryPrime {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := by
  simp only [Pre0AtEveryPrime.a, dif_pos h]

theorem towerAction_mul₂_atEveryPrime {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : SemidirectProduct.inl (d * d') ∈ T.E := T.D.mul_mem hd hd'
  rw [towerAction_eq_act_of_inl_mem₃_atEveryPrime T h, towerAction_eq_act_of_inl_mem₃_atEveryPrime T hd, towerAction_eq_act_of_inl_mem₃_atEveryPrime T hd']
  have e : (⟨_, h⟩ : T.E) = ⟨_, hd⟩ * ⟨_, hd'⟩ := Subtype.ext (map_mul _ _ _)
  rw [e, map_mul]
  rfl

theorem towerAction_one₃_atEveryPrime (z : T.KK) : T.a 1 z = z := by
  have h : SemidirectProduct.inl (1 : X.F) ∈ T.E := T.D.one_mem
  rw [towerAction_eq_act_of_inl_mem₃_atEveryPrime T h]
  have e : (⟨_, h⟩ : T.E) = 1 := Subtype.ext (map_one _)
  rw [e, map_one]
  rfl

theorem towerAction_algebraMap_ratFunc₂_atEveryPrime {d : X.F} (hd : d ∈ T.D) (r : RatFunc (Qb p)) :
    T.a d (algebraMap (RatFunc (Qb p)) T.KK r) = algebraMap (RatFunc (Qb p)) T.KK r := by
  rw [towerAction_eq_act_of_inl_mem₃_atEveryPrime T hd]
  exact T.fixX ⟨_, hd⟩ (SemidirectProduct.right_inl d) r

theorem towerAction_algebraMap_const₂_atEveryPrime {d : X.F} (hd : d ∈ T.D) (s : Qb p) :
    T.a d (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
  exact towerAction_algebraMap_ratFunc₂_atEveryPrime T hd _

theorem towerAction_faithful₂_atEveryPrime {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) : d = d' := by
  have e : T.act ⟨_, hd⟩ = T.act ⟨_, hd'⟩ := by
    ext z
    rw [← towerAction_eq_act_of_inl_mem₃_atEveryPrime T hd, ← towerAction_eq_act_of_inl_mem₃_atEveryPrime T hd', h]
  have := congrArg Subtype.val (T.faith e)
  exact SemidirectProduct.inl_injective this

def towerRingEquivAtEveryPrime {d : X.F} (hd : d ∈ T.D) : T.KK ≃+* T.KK := T.act ⟨_, hd⟩

theorem towerRingEquiv_apply_atEveryPrime {d : X.F} (hd : d ∈ T.D) (z : T.KK) : towerRingEquivAtEveryPrime T hd z = T.a d z := (towerAction_eq_act_of_inl_mem₃_atEveryPrime T hd z).symm

theorem exists_open_forall_towerAction_eq_self_atEveryPrime (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ T.D ⊓ N, T.a d z = z := by
  obtain ⟨N, U, hN, -, h⟩ := T.cont z
  refine ⟨N, hN, fun d hd => ?_⟩
  rw [towerAction_eq_act_of_inl_mem₃_atEveryPrime T hd.1]
  refine h ⟨_, hd.1⟩ ?_ ?_
  · simpa using hd.2
  · simp only [SemidirectProduct.right_inl, OneMemClass.coe_one]
    exact U.one_mem

theorem mem_fixedField_of_le₃_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) {z : T.KK} (hz : z ∈ T.M V) : z ∈ T.M V' :=
  fun d hd => hz d ⟨hd.1, h hd.2⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.GA
