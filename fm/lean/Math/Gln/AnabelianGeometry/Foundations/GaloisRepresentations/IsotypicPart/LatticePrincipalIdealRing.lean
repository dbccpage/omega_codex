import Mathlib

noncomputable section

namespace PadicSections
namespace G

@[reducible] def PadicIntAlgebra (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] :
    Algebra ℤ_[l] E := ((algebraMap ℚ_[l] E).comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra

attribute [local instance] PadicIntAlgebra

theorem isScalarTower_padicInt_padic (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] :
    IsScalarTower ℤ_[l] ℚ_[l] E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem padicIntegralClosure_isDedekindDomain (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] : IsDedekindDomain (integralClosure ℤ_[l] E) := by
  have := isScalarTower_padicInt_padic l E
  exact integralClosure.isDedekindDomain ℤ_[l] ℚ_[l] E

theorem isFractionRing_integralClosure_padicInt (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] : IsFractionRing (integralClosure ℤ_[l] E) E := by
  have := isScalarTower_padicInt_padic l E
  exact integralClosure.isFractionRing_of_finite_extension ℚ_[l] E

theorem isPrincipalIdealRing_integralClosure_padicInt (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] : IsPrincipalIdealRing (integralClosure ℤ_[l] E) := by
  have := isScalarTower_padicInt_padic l E
  have := padicIntegralClosure_isDedekindDomain l E
  have hinj : Function.Injective (algebraMap ℤ_[l] (integralClosure ℤ_[l] E)) := by
    intro a b h
    have h' : algebraMap ℚ_[l] E (a : ℚ_[l]) = algebraMap ℚ_[l] E (b : ℚ_[l]) :=
      congrArg (fun x : integralClosure ℤ_[l] E => (x : E)) h
    exact PadicInt.ext ((algebraMap ℚ_[l] E).injective h')
  have : Module.IsTorsionFree ℤ_[l] (integralClosure ℤ_[l] E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  apply IsPrincipalIdealRing.of_finite_primes
  have hfin := IsDedekindDomain.primesOver_finite (IsLocalRing.maximalIdeal ℤ_[l])
    (integralClosure ℤ_[l] E)
  apply (hfin.union (Set.finite_singleton ⊥)).subset
  intro P hP
  have hP' : P.IsPrime := hP
  by_cases h0 : P = ⊥
  · right; exact h0
  · left
    refine ⟨hP', ⟨?_⟩⟩
    have hu : (P.under ℤ_[l]).IsPrime := Ideal.IsPrime.under _ _
    have hne : P.under ℤ_[l] ≠ ⊥ := fun h => h0 (Ideal.eq_bot_of_comap_eq_bot h)
    have hm : (P.under ℤ_[l]).IsMaximal := hu.isMaximal hne
    exact (IsLocalRing.eq_maximalIdeal hm).symm

end G
end PadicSections
