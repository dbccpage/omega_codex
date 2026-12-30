import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Statements

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PadicSections
namespace G

noncomputable def LyndonIndependence.coeffL (R : Type) [CommRing R] {X : Type} (u : List X) :
    FreeAlgebra R X →ₗ[R] R where
  toFun a := LyndonWordBrackets.coeff R a u
  map_add' a b := by
    simp only [LyndonWordBrackets.coeff, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r a := by
    simp only [LyndonWordBrackets.coeff, map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, RingHom.id_apply]

theorem LyndonWordBrackets.indepOf (hL : LyndonWordBrackets.LeadSt) (hT : LyndonWordBrackets.TriSt) : LyndonWordBrackets.IndepSt := by
  intro R _ X _ l hLyn h0
  by_contra hne
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  set w := l.support.min' hs with hw
  have hwS : w ∈ l.support := Finset.min'_mem _ _
  have key : LyndonIndependence.coeffL R w (Finsupp.linearCombination R (LyndonWordBrackets.std (FreeAlgebra.ι R)) l) = l w := by
    rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_eq_single w]
    · simp only [Function.comp_apply, smul_eq_mul]
      change l w * LyndonWordBrackets.coeff R (LyndonWordBrackets.std (FreeAlgebra.ι R) w) w = l w
      rw [hL R X w (hLyn w hwS), mul_one]
    · intro v hv hvw
      simp only [Function.comp_apply, smul_eq_mul]
      change l v * LyndonWordBrackets.coeff R (LyndonWordBrackets.std (FreeAlgebra.ι R) v) w = 0
      by_cases hc : LyndonWordBrackets.coeff R (LyndonWordBrackets.std (FreeAlgebra.ι R) v) w = 0
      · rw [hc, mul_zero]
      · exfalso
        have h1 : v ≤ w := hT R X v w (hLyn v hv) hc
        have h2 : w ≤ v := Finset.min'_le _ _ hv
        exact hvw (le_antisymm h1 h2)
    · intro h; exact absurd hwS h
  rw [h0, map_zero] at key
  exact (Finsupp.mem_support_iff.mp hwS) key.symm

end G
end PadicSections
