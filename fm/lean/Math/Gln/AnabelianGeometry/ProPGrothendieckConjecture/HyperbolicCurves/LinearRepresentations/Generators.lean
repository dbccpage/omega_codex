import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.TripodInfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Polynomial
theorem exists_injective_character_and_not_finiteDimensional (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [c : IsCyclotomicExtension (Set.range (p ^ ·)) ℚ_[p] K] :
    (∃ ρ : (K ≃ₐ[ℚ_[p]] K) →* GL (Fin 1) ℤ_[p], Continuous ρ ∧ Function.Injective ρ) ∧ ¬ FiniteDimensional ℚ_[p] K := by
  have p0 : ∀ m, p ^ m ≠ 0 := fun m => pow_ne_zero _ hp.1.ne_zero
  have H : ∀ m, ∃ z : K, IsPrimitiveRoot z (p ^ m) := fun m => c.exists_isPrimitiveRoot ⟨m, rfl⟩ (p0 m)
  have _ (i) : HasEnoughRootsOfUnity K (p ^ i) := ⟨H i, rootsOfUnity.isCyclic _ _⟩
  refine ⟨⟨(Units.map (Matrix.scalar (Fin 1) : ℤ_[p] →+* _).toMonoidHom).comp ((cyclotomicCharacter K p).comp (MulSemiringAction.toRingAut Gal(K/ℚ_[p]) K)), ?_, ?_⟩, fun f => ?_⟩
  · refine (Continuous.units_map _ ?_).comp (cyclotomicCharacter.continuous p ℚ_[p] K)
    exact continuous_pi fun i => continuous_pi fun j => by
      rw [Subsingleton.elim j i]; simpa using continuous_id'
  · refine (Units.map_injective (fun a b h => Matrix.scalar_inj.1 h)).comp fun s t h => ?_
    refine IsCyclotomicExtension.algEquiv_eq_of_apply_eq (Set.range (p ^ ·)) ℚ_[p] K ?_
    rintro _ ⟨m, rfl⟩ -
    obtain ⟨z, hz⟩ := H m
    refine ⟨z, hz, (cyclotomicCharacter.spec p s.toRingEquiv z hz.pow_eq_one).trans (Eq.trans ?_ (cyclotomicCharacter.spec p t.toRingEquiv z hz.pow_eq_one).symm)⟩
    exact congrArg (fun u : ℤ_[p]ˣ => z ^ (u.val.toZModPow m).val) h
  · set n := Module.finrank ℚ_[p] K
    obtain ⟨z, hz⟩ := H (n + 1)
    have := NeZero.mk (p0 (n + 1))
    have e := hz.minpoly_eq_cyclotomic_of_irreducible (ProPGrothendieck.AbsoluteGenusZero.N.s1_irr p n)
    have l := minpoly.natDegree_le (A := ℚ_[p]) z
    rw [← e, natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.1] at l
    have := Nat.lt_pow_self (n := n) hp.1.one_lt
    have := hp.1.two_le
    have : p ^ n * 1 ≤ p ^ n * (p - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
theorem exists_padicLieExtension_example : ML' := fun p hp p2 h => by
  have := Fact.mk hp
  have c := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot (Set.range (p ^ ·)) ℚ_[p] (AlgebraicClosure ℚ_[p]) fun n _ n0 =>
    have := NeZero.mk n0
    HasEnoughRootsOfUnity.exists_primitiveRoot _ n
  have := c.isGalois
  obtain ⟨⟨ρ, a, b⟩, f⟩ := exists_injective_character_and_not_finiteDimensional p _ (c := c)
  exact f (h p 1 ℚ_[p] _ ρ p2 a b rfl)
end ProPGrothendieck.HyperbolicCurves
