import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.LogarithmicFormsIndependent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerIsGalois

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X} (T : R.Pre0AtEveryPrime A)

theorem linearIndependent_inv_x_sub_algebraMap_atEveryPrime {m : ℕ} (a : Fin m → Qb p) (ha : Function.Injective a) :
    LinearIndependent (Qb p) fun j => (T.x - algebraMap (Qb p) T.KK (a j))⁻¹ := by
  have e : ∀ j, (T.x - algebraMap (Qb p) T.KK (a j))⁻¹ = (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) T.KK)
      ((algebraMap (Qb p)[X] (RatFunc (Qb p)) (Polynomial.X - C (a j)))⁻¹) := fun j => by
    rw [map_inv₀, IsScalarTower.coe_toAlgHom', map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rfl
  simp only [e]
  exact (linearIndependent_inv_X_sub_C a ha).map' (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) T.KK).toLinearMap
    (LinearMap.ker_eq_bot.2 (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) T.KK).toRingHom.injective)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
