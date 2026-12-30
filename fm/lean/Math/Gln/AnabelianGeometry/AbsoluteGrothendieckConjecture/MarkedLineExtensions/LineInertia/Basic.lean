import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

abbrev AA : Type := algebraicClosure K Ω

theorem isAlgClosed_of_isAlgClosure_ratFunc (K Ω : Type) [Field K] [Field Ω] [Algebra (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] :
    IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc K)

theorem ge_closed : IsAlgClosed (AA K Ω) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc K)
  exact (IsAlgClosed.algebraicClosure_eq_bot_iff (AA K Ω) Ω).1 (algebraicClosure.algebraicClosure_eq_bot K Ω)

instance : IsAlgClosed (AA K Ω) := ge_closed K Ω

abbrev tt : Ω := algebraMap (RatFunc K) Ω RatFunc.X

theorem transcendental_lineCoordinate : Transcendental K (tt K Ω) := by
  intro h
  rw [isAlgebraic_algebraMap_iff (algebraMap (RatFunc K) Ω).injective] at h
  exact RatFunc.transcendental_X h

theorem ge_tr : Transcendental (AA K Ω) (tt K Ω) :=
  (Algebra.IsAlgebraic.transcendental_iff K (AA K Ω)).1 (transcendental_lineCoordinate K Ω)

def ev : (AA K Ω)[X] →+* Ω := Polynomial.eval₂RingHom (algebraMap (AA K Ω) Ω) (tt K Ω)

theorem ge_ev_ne {p : (AA K Ω)[X]} (hp : p ≠ 0) : ev K Ω p ≠ 0 := by
  intro h
  exact ge_tr K Ω ⟨p, hp, by rw [Polynomial.aeval_def]; exact h⟩

def phi : RatFunc (AA K Ω) →+* Ω :=
  RatFunc.liftRingHom (ev K Ω) fun p hp ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact ge_ev_ne K Ω (nonZeroDivisors.ne_zero hp)

instance ge_alg : Algebra (RatFunc (AA K Ω)) Ω := (phi K Ω).toAlgebra

theorem ge_phi_alg (f : RatFunc (AA K Ω)) : algebraMap (RatFunc (AA K Ω)) Ω f = phi K Ω f := rfl

theorem ge_phi_poly (p : (AA K Ω)[X]) :
    algebraMap (RatFunc (AA K Ω)) Ω (algebraMap _ _ p) = ev K Ω p := by
  rw [ge_phi_alg, phi, RatFunc.liftRingHom_algebraMap]

theorem ge_phi_C (c : AA K Ω) : algebraMap (RatFunc (AA K Ω)) Ω (RatFunc.C c) = algebraMap (AA K Ω) Ω c := by
  rw [← RatFunc.algebraMap_C, ge_phi_poly, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

theorem ge_phi_X : algebraMap (RatFunc (AA K Ω)) Ω RatFunc.X = tt K Ω := by
  rw [← RatFunc.algebraMap_X, ge_phi_poly, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

instance ge_tow : IsScalarTower (AA K Ω) (RatFunc (AA K Ω)) Ω :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [RatFunc.algebraMap_eq_C, ge_phi_C]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
