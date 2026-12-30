import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps

open NumberField
open QuaternionForms.Weil.Numbers
open scoped Pointwise

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (Qb)

theorem Prime.under_eq {P Q : Ideal (𝓞 Qb)} [P.IsPrime] [Q.IsPrime] {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 Qb) ∈ P) (h' : (p : 𝓞 Qb) ∈ Q) :
    P.under (𝓞 (⊥ : CharactersWithLocalConditions.Fld)) = Q.under (𝓞 (⊥ : CharactersWithLocalConditions.Fld)) := by
  have := Fact.mk hp
  have e (R : Ideal (𝓞 Qb)) [R.IsPrime] (k : (p : 𝓞 Qb) ∈ R) : Ideal.span {(p : ℤ)} = R.under ℤ :=
    Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using k))
  ext a
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, algebraMap ℤ _ m = a := by
    obtain ⟨r, hr⟩ := (IntermediateField.botEquiv ℚ Qb).symm.surjective a
    have : IsIntegral ℤ r := (isIntegral_algEquiv ((IntermediateField.botEquiv ℚ Qb).symm.restrictScalars ℤ)).1 
      (by convert a.isIntegral_coe; exacts [Subsingleton.elim _ _, hr])
    obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    exact ⟨m, RingOfIntegers.ext (by simpa using hr)⟩
  simpa [Ideal.mem_comap] using Ideal.ext_iff.1 ((e P h).symm.trans (e Q h')) m

theorem s_prime : St_prime := by
  intro x
  have := x.max
  obtain ⟨p, hp, h⟩ : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 Qb) ∈ x.P := by
    have : Finite (𝓞 x.k ⧸ x.v.asIdeal) := x.v.asIdeal.finiteQuotientOfFreeOfNeBot x.v.ne_bot
    have := x.v.isPrime
    refine ⟨_, CharP.char_is_prime (𝓞 x.k ⧸ x.v.asIdeal) (ringChar _), ?_⟩
    have k := Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast (Ideal.Quotient.mk x.v.asIdeal) _).trans ringChar.Nat.cast_ringChar)
    generalize ringChar (𝓞 x.k ⧸ x.v.asIdeal) = p at k ⊢
    rwa [← x.ov, Ideal.mem_comap, map_natCast] at k
  have := Fact.mk hp
  let ι : Qb →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  obtain ⟨g, -, e⟩ := CharactersWithLocalConditions.trans_primes ⊥ x.P (place ι) (Prime.under_eq hp h (prime_mem ι))
  refine ⟨⟨p, hp⟩, ι.toRingHom.comp g.toRingEquiv.toRingHom, fun a => ?_⟩
  rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), ← e, mem_place]
  rfl

end GeneralLinearForms.LocalLanglandsComparisonSteps
