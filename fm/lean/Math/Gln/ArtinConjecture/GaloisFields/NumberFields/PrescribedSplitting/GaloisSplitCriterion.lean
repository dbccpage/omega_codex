import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.ExponentNonzero
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField Polynomial Ideal
namespace ArtinGaloisProofs.SplitPrimesGaloisFields

theorem galois_split {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] (θ : 𝓞 M)
    {p : ℕ} [hp : Fact p.Prime]
    (hexp : ¬ p ∣ RingOfIntegers.exponent θ) (hdisc : ¬ (p : ℤ) ∣ discr M)
    {n : ℤ} (hn : (p : ℤ) ∣ (minpoly ℤ θ).eval n)
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] :
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hP0 : P ≠ ⊥ := by
    intro h0
    have : (p : ℤ) ∈ P.under ℤ := by
      rw [← (inferInstance : P.LiesOver (span {(p : ℤ)})).over]; exact mem_span_singleton_self _
    rw [h0] at this
    simp [hp.out.ne_zero] at this
  haveI hPm : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  refine ⟨?_, ?_⟩
  · haveI := (NumberField.not_dvd_discr_iff_forall_liesOver M (𝓞 M) hpz).1 hdisc P hPm inferInstance
    exact Ideal.ramificationIdx_eq_one P ℤ
  set gb := (minpoly ℤ θ).map (Int.castRingHom (ZMod p))
  have hgb0 : gb ≠ 0 := (minpoly.monic θ.isIntegral).map _ |>.ne_zero
  have hroot : (X - C (n : ZMod p)) ∣ gb := by
    rw [dvd_iff_isRoot, IsRoot, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hn
  obtain ⟨Q, hQ, hQa⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hgb0
    (irreducible_X_sub_C _) hroot
  have hQd : Q.natDegree = 1 := by
    rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hQa), natDegree_X_sub_C]
  have hQm : Q ∈ RingOfIntegers.monicFactorsMod θ p := Multiset.mem_toFinset.2 hQ
  set P₀ := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm ⟨Q, hQm⟩
  have hf0 := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hexp hQm
  rw [hQd] at hf0
  haveI : (P₀ : Ideal (𝓞 M)).IsPrime := P₀.2.1
  haveI : (P₀ : Ideal (𝓞 M)).LiesOver (span {(p : ℤ)}) := P₀.2.2
  rw [Ideal.inertiaDeg_eq_of_isGaloisGroup (span {(p : ℤ)}) P (P₀ : Ideal (𝓞 M)) Gal(M/ℚ), hf0]

end ArtinGaloisProofs.SplitPrimesGaloisFields
