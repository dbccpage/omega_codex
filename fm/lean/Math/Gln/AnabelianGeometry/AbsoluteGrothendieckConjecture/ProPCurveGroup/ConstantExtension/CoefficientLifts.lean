import Mathlib

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open Polynomial
noncomputable section

theorem ratFunc_ringHom_ext_const_X₂ {K L : Type} [Field K] [Field L] (f g : RatFunc K →+* L)
    (hC : ∀ c : K, f (algebraMap K (RatFunc K) c) = g (algebraMap K (RatFunc K) c))
    (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have h : f.comp (algebraMap K[X] (RatFunc K)) = g.comp (algebraMap K[X] (RatFunc K)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact hC c
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
      exact hX
  exact IsLocalization.ringHom_ext (nonZeroDivisors K[X]) h

theorem adjoinRoot_ringHom_ext_of_root {R S : Type} [CommRing R] [CommRing S] {P : R[X]} (f g : AdjoinRoot P →+* S)
    (h1 : ∀ r : R, f (AdjoinRoot.of P r) = g (AdjoinRoot.of P r))
    (h2 : f (AdjoinRoot.root P) = g (AdjoinRoot.root P)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro r
    exact h1 r
  · exact h2

def adjoinRootCoeffLift {R : Type} [CommRing R] (P : R[X]) (s : R →+* R) (hs : P.map s = P) :
    AdjoinRoot P →+* AdjoinRoot P :=
  AdjoinRoot.lift ((AdjoinRoot.of P).comp s) (AdjoinRoot.root P) (by
    rw [← Polynomial.eval₂_map, hs]
    exact AdjoinRoot.eval₂_root P)

theorem adjoinRootCoeffLift_of {R : Type} [CommRing R] (P : R[X]) (s : R →+* R) (hs : P.map s = P) (r : R) :
    adjoinRootCoeffLift P s hs (AdjoinRoot.of P r) = AdjoinRoot.of P (s r) := by
  simp [adjoinRootCoeffLift]

theorem adjoinRootCoeffLift_root {R : Type} [CommRing R] (P : R[X]) (s : R →+* R) (hs : P.map s = P) :
    adjoinRootCoeffLift P s hs (AdjoinRoot.root P) = AdjoinRoot.root P := by
  simp [adjoinRootCoeffLift]

theorem adjoinRootCoeffLift_comp {R : Type} [CommRing R] (P : R[X]) (s t : R →+* R) (hs : P.map s = P)
    (ht : P.map t = P) (hst : P.map (s.comp t) = P) :
    (adjoinRootCoeffLift P s hs).comp (adjoinRootCoeffLift P t ht) = adjoinRootCoeffLift P (s.comp t) hst := by
  apply adjoinRoot_ringHom_ext_of_root
  · intro r
    simp only [RingHom.comp_apply, adjoinRootCoeffLift_of]
  · simp only [RingHom.comp_apply, adjoinRootCoeffLift_root]

theorem adjoinRootCoeffLift_id {R : Type} [CommRing R] (P : R[X]) (h : P.map (RingHom.id R) = P) :
    adjoinRootCoeffLift P (RingHom.id R) h = RingHom.id _ := by
  apply adjoinRoot_ringHom_ext_of_root
  · intro r
    simp only [adjoinRootCoeffLift_of, RingHom.id_apply]
  · simp only [adjoinRootCoeffLift_root, RingHom.id_apply]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
