import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.SchurPrimeDivisors
import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.GaloisSplitCriterion
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField Polynomial Ideal IsDedekindDomain
namespace ArtinGaloisProofs.SplitPrimesGaloisFields

theorem split_inf (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] :
    {l : ℕ | l.Prime ∧ ∀ P : HeightOneSpectrum (𝓞 L), (l : 𝓞 L) ∈ P.asIdeal →
      P.asIdeal.ramificationIdx ℤ = 1 ∧ P.asIdeal.inertiaDeg ℤ = 1}.Infinite := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  set M := IntermediateField.normalClosure ℚ L (AlgebraicClosure ℚ)
  haveI : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ L (AlgebraicClosure ℚ)
  haveI : NumberField M := { }
  haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  haveI : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  haveI : Normal ℚ M := normalClosure.normal ℚ L (AlgebraicClosure ℚ)
  haveI : IsGalois ℚ M := { }
  have hLM : L ≤ M := IntermediateField.le_normalClosure L
  letI : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  haveI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  haveI : Algebra.IsAlgebraic ℤ M := Algebra.IsAlgebraic.trans ℤ ℚ M
  obtain ⟨y, hy, hyi⟩ := IsAlgebraic.exists_integral_multiple (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) α)
  set θ : 𝓞 M := ⟨y • α, hyi⟩
  have hθ : Algebra.adjoin ℚ {(θ : M)} = ⊤ := by
    have h1 : IntermediateField.adjoin ℚ {(θ : M)} = ⊤ := by
      rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
      have hy' : ((y : ℚ)) ≠ 0 := by exact_mod_cast hy
      have : α = ((y : ℚ))⁻¹ • (θ : M) := by
        show α = ((y : ℚ))⁻¹ • (y • α)
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hy', one_smul]
      rw [this]
      exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self ℚ _)
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _), h1,
      IntermediateField.top_toSubalgebra]
  have he0 := exponent_ne_zero θ hθ
  have hd0 : discr M ≠ 0 := discr_ne_zero M
  have hg : (minpoly ℤ θ).divX ≠ 0 := by
    intro h
    rw [divX_eq_zero_iff] at h
    have h2 := minpoly.natDegree_pos θ.isIntegral
    rw [h, natDegree_C] at h2
    exact lt_irrefl 0 h2
  set bad : Finset ℕ := Nat.divisors (RingOfIntegers.exponent θ) ∪ Nat.divisors (discr M).natAbs
  refine ((schur _ hg).sdiff bad.finite_toSet).mono ?_
  rintro p ⟨⟨hp, n, hn⟩, hbad⟩
  haveI := Fact.mk hp
  have hexp : ¬ p ∣ RingOfIntegers.exponent θ := fun h =>
    hbad (Finset.mem_union_left _ (Nat.mem_divisors.2 ⟨h, he0⟩))
  have hdisc : ¬ (p : ℤ) ∣ discr M := fun h =>
    hbad (Finset.mem_union_right _ (Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 h, Int.natAbs_ne_zero.2 hd0⟩))
  refine ⟨hp, fun P hPp => ?_⟩
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  haveI hPL : P.asIdeal.LiesOver (span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff P.isPrime.ne_top hpz).2 (by simpa using hPp)
  obtain ⟨⟨Q, hQ1, hQ2⟩⟩ := P.asIdeal.nonempty_primesOver (S := 𝓞 M)
  haveI hQ3 : Q.LiesOver (span {(p : ℤ)}) := LiesOver.trans Q P.asIdeal _
  obtain ⟨e1, f1⟩ := galois_split θ hexp hdisc hn Q
  have e2 := Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have f2 := Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  rw [e1] at e2; rw [f1] at f2
  exact ⟨Nat.eq_one_of_mul_eq_one_right e2.symm, Nat.eq_one_of_mul_eq_one_right f2.symm⟩

end ArtinGaloisProofs.SplitPrimesGaloisFields
