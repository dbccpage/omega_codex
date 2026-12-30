import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.PlaceExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_place_comap_fixed_field_eq_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
    ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_ringHom_eq (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · have h1 : algebraMap (Qb p) (T.M V) c ∈ b.1 := b.2.1 c
    rw [← hO, ValuationSubring.mem_comap] at h1
    exact h1
  · apply b.2.2
    rw [← hO, h]
    ext z
    simp

theorem towerAction_eq_act_inl₃_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = T.act ⟨SemidirectProduct.inl d, hd⟩ z := dif_pos hd

theorem towerAction_mul₃_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : d * d' ∈ T.D := T.D.mul_mem hd hd'
  rw [towerAction_eq_act_inl₃_atEveryPrime h, towerAction_eq_act_inl₃_atEveryPrime hd, towerAction_eq_act_inl₃_atEveryPrime hd']
  have : (⟨SemidirectProduct.inl (d * d'), h⟩ : T.E) = ⟨SemidirectProduct.inl d, hd⟩ * ⟨SemidirectProduct.inl d', hd'⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]
  rfl

theorem towerAction_one₄_atEveryPrime (T : Pre0AtEveryPrime A) (z : T.KK) : T.a 1 z = z := by
  have h : (1 : X.F) ∈ T.D := T.D.one_mem
  rw [towerAction_eq_act_inl₃_atEveryPrime h]
  have : (⟨SemidirectProduct.inl 1, h⟩ : T.E) = 1 := Subtype.ext (map_one SemidirectProduct.inl)
  rw [this, map_one]
  rfl

theorem towerAction_apply_inv_apply₂_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d (T.a d⁻¹ z) = z := by
  rw [← towerAction_mul₃_atEveryPrime hd (T.D.inv_mem hd), mul_inv_cancel, towerAction_one₄_atEveryPrime]

theorem towerAction_faithful₃_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) :
    d = d' := by
  have h1 : T.act ⟨SemidirectProduct.inl d, hd⟩ = T.act ⟨SemidirectProduct.inl d', hd'⟩ := by
    ext z; rw [← towerAction_eq_act_inl₃_atEveryPrime hd, ← towerAction_eq_act_inl₃_atEveryPrime hd']; exact h z
  have h2 := congrArg Subtype.val (T.faith h1)
  exact SemidirectProduct.inl_injective h2

theorem towerAction_apply_of_mem_fixed_field_atEveryPrime {T : Pre0AtEveryPrime A} {V : Subgroup X.F} {d : X.F} (hd : d ∈ T.D ⊓ V) (z : T.KK) (hz : z ∈ T.M V) :
    T.a d z = z := hz d hd

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
