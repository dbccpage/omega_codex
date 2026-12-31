import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.FieldAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerIsGalois

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X} (T : R.Pre0AtEveryPrime A)

def geometricRingHomAtEveryPrime (hE : T.E = ⊤) (v : X.F) : T.KK →+* T.KK :=
  (T.act ⟨SemidirectProduct.inl v, hE ▸ Subgroup.mem_top _⟩ : T.KK ≃+* T.KK).toRingHom

theorem action_eq_geometricRingHom_atEveryPrime (hE : T.E = ⊤) (v : X.F) (z : T.KK) : T.a v z = geometricRingHomAtEveryPrime T hE v z := by
  unfold R.Pre0AtEveryPrime.a
  rw [dif_pos (hE ▸ Subgroup.mem_top _)]
  rfl

theorem geometricRingHom_mul_atEveryPrime (hE : T.E = ⊤) (v w : X.F) : geometricRingHomAtEveryPrime T hE (v * w) = (geometricRingHomAtEveryPrime T hE v).comp (geometricRingHomAtEveryPrime T hE w) := by
  ext z
  have : (⟨SemidirectProduct.inl (v * w), hE ▸ Subgroup.mem_top _⟩ : T.E) =
      ⟨SemidirectProduct.inl v, hE ▸ Subgroup.mem_top _⟩ * ⟨SemidirectProduct.inl w, hE ▸ Subgroup.mem_top _⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl v w)
  simp only [geometricRingHomAtEveryPrime, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [this, map_mul]
  rfl

theorem geometricRingHom_alg_atEveryPrime (hE : T.E = ⊤) (v : X.F) (s : Qb p) :
    geometricRingHomAtEveryPrime T hE v (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  simp only [geometricRingHomAtEveryPrime, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [T.semi]
  simp [SemidirectProduct.right_inl]

theorem geometricRingHom_x_atEveryPrime (hE : T.E = ⊤) (v : X.F) : geometricRingHomAtEveryPrime T hE v T.x = T.x := by
  simp only [geometricRingHomAtEveryPrime, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact T.fixX _ (SemidirectProduct.right_inl v) _

def towerRootOfUnityAtEveryPrime (k : ℕ) : T.KK := algebraMap (Qb p) T.KK (algClosureRootOfUnity p k)

theorem towerRootOfUnity_prim_atEveryPrime (k : ℕ) : IsPrimitiveRoot (towerRootOfUnityAtEveryPrime T k) (p ^ k) :=
  (R.LogarithmicForms.isPrimitiveRoot_epsK₂ p k).map_of_injective (algebraMap (Qb p) T.KK).injective

theorem towerRootOfUnity_succ_atEveryPrime (k : ℕ) : towerRootOfUnityAtEveryPrime T (k + 1) ^ p = towerRootOfUnityAtEveryPrime T k := by
  rw [towerRootOfUnityAtEveryPrime, ← map_pow, R.LogarithmicForms.epsK_succ_pow₂]; rfl

theorem tower_x_sub_algebraMap_ne_zero_atEveryPrime (a : Qb p) : T.x - algebraMap (Qb p) T.KK a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK, R.Pre0AtEveryPrime.x, ← map_sub]
  refine (map_ne_zero _).2 ?_
  rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (Qb p)) (RatFunc (Qb p)))).2
    (Polynomial.X_sub_C_ne_zero a)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
