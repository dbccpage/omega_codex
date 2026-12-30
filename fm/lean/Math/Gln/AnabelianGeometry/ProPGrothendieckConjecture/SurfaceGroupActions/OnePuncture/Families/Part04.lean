import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.LinearisationNaturality

namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix ProPGrothendieck.SurfaceGroupOuterActions.B
theorem onePunctureFamilies_DX_holds : ExistsDerivationAtLoop := by
  intro A n G _ _ _ _ g a b r D hD
  let u := r.toHomUnits
  let c : G → Matrix n n A := fun y => D y * (u y)⁻¹.1
  have m : ∀ x y, c (x * y) = c x + ad (u x) (c y) := fun x y => by
    have e : r y * (u y)⁻¹.1 = 1 := (u y).mul_inv
    simp only [c, hD, map_mul, _root_.mul_inv_rev, Units.val_mul, add_mul, ad, mul_assoc]
    rw [← mul_assoc (r y), e, one_mul]; rfl
  have o : c 1 = 0 := by simpa [adjoint_one_apply] using m 1 1
  have i : ∀ x y, c (x * y⁻¹) = c x - ad (u x * (u y)⁻¹) (c y) := fun x y => by
    rw [eq_sub_iff_add_eq, ← map_inv, ← map_mul, ← m, inv_mul_cancel_right]
  have k : c (rel a b) = RelationDerivative (u ∘ a) (u ∘ b) (D ∘ Sum.elim a b) := by
    induction g with
    | zero => simpa [rel, RelationDerivative] using o
    | succ g ih =>
      rw [surface_relation_succ, m, ih, relationDerivative_succ, cm, i, i, m]
      simp only [map_mul, map_inv]
      congr 3
      funext j; cases j <;> rfl
  rw [← k]
  exact (Units.inv_mul_cancel_right _ (u (rel a b))).symm
end ProPGrothendieck.SurfaceGroupOuterActions.K
