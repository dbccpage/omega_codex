import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteNormalization.FiniteOfComp
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteNormalization.FrobeniusFinite

namespace PadicSections.G.PolynomialIntegralClosure

open MvPolynomial IsPurelyInseparable

theorem core (k : Type) [Field k] [PerfectField k] (s : ℕ) (E : Type) [Field E]
    [Algebra (MvPolynomial (Fin s) k) E] [Algebra (FractionRing (MvPolynomial (Fin s) k)) E]
    [IsScalarTower (MvPolynomial (Fin s) k) (FractionRing (MvPolynomial (Fin s) k)) E]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin s) k)) E] :
    Module.Finite (MvPolynomial (Fin s) k) (integralClosure (MvPolynomial (Fin s) k) E) := by
  classical
  obtain ⟨p, hp⟩ := ExpChar.exists k
  set A := MvPolynomial (Fin s) k
  set K := FractionRing A
  have : ExpChar A p := expChar_of_injective_ringHom (algebraMap k A).injective p
  have : ExpChar E p :=
    expChar_of_injective_ringHom ((algebraMap A E).comp (algebraMap k A)).injective p
  have : ExpChar K p :=
    expChar_of_injective_ringHom ((algebraMap A K).comp (algebraMap k A)).injective p
  set S := separableClosure K E
  have : ExpChar S p := expChar_of_injective_algebraMap (algebraMap K S).injective p
  have : HasExponent S E := hasExponent_of_finiteDimensional
  obtain ⟨e, he⟩ := (hasExponent_iff' S E p).mp inferInstance
  have hT : Module.Finite A (integralClosure A S) :=
    IsIntegralClosure.finite A K S (integralClosure A S)
  have : IsScalarTower A S E := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A K E, IsScalarTower.algebraMap_apply A K S]; rfl)
  set g : S →ₐ[A] E := IsScalarTower.toAlgHom A S E
  have hg : Function.Injective g := fun x y h => (algebraMap S E).injective h
  set C := (integralClosure A S).map g
  have hC : Module.Finite A C :=
    Module.Finite.equiv (Subalgebra.equivMapOfInjective (integralClosure A S) g hg).toLinearEquiv
  set B := integralClosure A E
  have hmem : ∀ b : B, iterateFrobenius E p e (b : E) ∈ C := by
    intro b
    obtain ⟨y, hy⟩ := he (b : E)
    refine ⟨y, ?_, ?_⟩
    · change IsIntegral A y
      have hb : IsIntegral A ((b : E) ^ p ^ e) := b.2.pow _
      rw [← hy] at hb
      exact (isIntegral_algHom_iff g hg).mp hb
    · exact hy
  let jE : B →+* E := (iterateFrobenius E p e).comp (algebraMap B E)
  let j : B →+* C := jE.codRestrict C.toSubring hmem
  have hj : Function.Injective j := by
    intro x y hxy
    have h2 : jE x = jE y := congrArg Subtype.val hxy
    exact Subtype.ext (iterateFrobenius_inj E p e h2)
  have hcomp : j.comp (algebraMap A B) = (algebraMap A C).comp (iterateFrobenius A p e) := by
    refine RingHom.ext fun a => Subtype.ext ?_
    change (algebraMap A E a) ^ p ^ e = algebraMap A E (a ^ p ^ e)
    rw [map_pow]
  have hfin : (j.comp (algebraMap A B)).Finite := by
    rw [hcomp]
    exact RingHom.Finite.comp (RingHom.finite_algebraMap.mpr hC)
      (PadicSections.G.FrobeniusFiniteness.frob_finite k p e s)
  exact RingHom.finite_algebraMap.mp (PadicSections.G.FiniteOfComposite.finite_of_comp _ j hj hfin)

end PadicSections.G.PolynomialIntegralClosure
