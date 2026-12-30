import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.NormalClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.RootsOfUnity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.HermiteTheorem.Main

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open IntermediateField NumberField Module

theorem isGalois_normalClosure_of_algHom (F K A : Type) [Field F] [CharZero F] [Field K] [Field A] [Algebra F K] [Algebra F A]
    [IsAlgClosure F A] (f : K →ₐ[F] A) : IsGalois F (normalClosure F K A) := by
  have : Nonempty (K →ₐ[F] A) := ⟨f⟩
  exact ⟨⟩

section
variable (F k A : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Field A] [Algebra F k] [Algebra F A]
  [Algebra k A] [IsScalarTower F k A] [IsAlgClosure F A]

theorem inertia_fixes_base_of_not_mem : ∃ R : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime] (j : A →+* PadicAlgCl p) (σ : A ≃ₐ[F] A), p ∉ R →
    actsAsResiduePow 1 j σ → ∀ x : k, σ (algebraMap k A x) = algebraMap k A x := by
  have := isGalois_normalClosure_of_algHom F k A (IsScalarTower.toAlgHom F k A)
  obtain ⟨R, hR⟩ := inertia_fixes_finite_galois_of_not_mem F A (normalClosure F k A)
  exact ⟨R, fun p _ j σ h1 h2 x => hR p j σ h1 h2 _
    ((IsScalarTower.toAlgHom F k A).fieldRange_le_normalClosure ⟨x, rfl⟩)⟩

theorem exists_unramified_galois_closure_finrank_le (S : Finset ℕ) (B : ℕ) : ∃ S' : Finset ℕ, (∀ p ∈ S', p.Prime) ∧ ∀ M : IntermediateField k A,
    FiniteDimensional k M → finrank k M ≤ B →
    (∀ (p : ℕ) [Fact p.Prime] (j : A →+* PadicAlgCl p) (σ : A ≃ₐ[k] A), p ∉ S → actsAsResiduePow 1 j σ → ∀ z ∈ M, σ z = z) →
    ∃ N : IntermediateField F A, M.restrictScalars F ≤ N ∧ FiniteDimensional F N ∧ IsGalois F N ∧
      finrank F N ≤ (finrank F k * B) ^ (finrank F k * B) ∧
      ∀ Q : Ideal (𝓞 N), Q.IsPrime → Q ≠ ⊥ → (∀ p ∈ S', (p : 𝓞 N) ∉ Q) →
        ∀ σ : N ≃ₐ[F] N, (∀ a : 𝓞 N, σ • a - a ∈ Q) → σ = 1 := by
  classical
  obtain ⟨R, hR⟩ := inertia_fixes_base_of_not_mem F k A
  refine ⟨(S ∪ R).filter Nat.Prime, fun p hp => (Finset.mem_filter.1 hp).2, fun M m1 m2 m3 => ?_⟩
  have f1 : FiniteDimensional F M := Module.Finite.trans k M
  have f2 : FiniteDimensional F (M.restrictScalars F) := f1
  have f3 : finrank F (M.restrictScalars F) ≤ finrank F k * B := by
    change finrank F M ≤ _
    rw [← finrank_mul_finrank F k M]
    exact Nat.mul_le_mul_left _ m2
  let N := normalClosure F (M.restrictScalars F) A
  have g1 : IsGalois F N := isGalois_normalClosure_of_algHom F _ A (M.restrictScalars F).val
  have g2 : FiniteDimensional F N := inferInstance
  refine ⟨N, le_normalClosure _, g2, g1, finrank_normalClosure_le_pow_self _ f3, fun Q q1 q2 q3 s hs => ?_⟩
  have : NumberField N := NumberField.of_module_finite F N
  obtain ⟨p, hp, hpQ⟩ := exists_prime_natCast_mem_of_ne_bot Q q1 q2
  have : Fact p.Prime := ⟨hp⟩
  have h1 : p ∉ S ∪ R := fun h => q3 p (Finset.mem_filter.2 ⟨h, hp⟩) hpQ
  rw [Finset.mem_union, not_or] at h1
  obtain ⟨j, σ, h2, h3, -⟩ := frobeniusPowerExtends_holds F A (PadicAlgCl p) p hp (padicAlgCl_norm_p_lt_one p) N Q q1 hpQ 0 s
    (fun a => by rw [pow_zero, pow_one]; exact hs a)
  rw [pow_zero] at h2
  have h4 : ∀ z ∈ N, σ z = z := apply_eq_self_on_normalClosure_of_conj _ σ fun τ z hz => by
    have h5 := actsAsResiduePow_conj τ⁻¹ h2
    rw [inv_inv] at h5
    let ρ : A ≃ₐ[k] A := AlgEquiv.ofRingEquiv (f := (τ⁻¹ * σ * τ).toRingEquiv) (hR p _ _ h1.2 h5)
    exact m3 p _ ρ h1.1 h5 z hz
  exact AlgEquiv.ext fun x => Subtype.ext ((h3 x).symm.trans (h4 x x.2))
end

theorem finite_extensions_fixed_by_inertia {k A : Type} [Field k] [NumberField k] [Field A] [CharZero A] [Algebra k A] [IsAlgClosure k A]
    (S : Finset ℕ) (B : ℕ) : {M : IntermediateField k A | FiniteDimensional k M ∧ finrank k M ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (j : A →+* PadicAlgCl p) (σ : A ≃ₐ[k] A), p ∉ S → actsAsResiduePow 1 j σ →
      ∀ z ∈ M, σ z = z}.Finite := by
  have : IsAlgClosure ℚ A := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.trans ℚ k A⟩
  obtain ⟨S', h1, h2⟩ := exists_unramified_galois_closure_finrank_le ℚ k A S B
  have hF := hermiteFiniteness_holds A S' ((finrank ℚ k * B) ^ (finrank ℚ k * B)) h1
  have hG := hF.biUnion fun N _ => haveI := N.2; finite_intermediateField_le N.1
  refine Set.Finite.of_finite_image (f := fun M => M.restrictScalars ℚ) (hG.subset ?_)
    (restrictScalars_injective ℚ).injOn
  rintro _ ⟨M, ⟨m1, m2, m3⟩, rfl⟩
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := h2 M m1 m2 m3
  refine Set.mem_iUnion₂.2 ⟨⟨N, n2⟩, ⟨?_, ?_, ?_⟩, n1⟩
  · exact n3
  · exact n4
  · exact fun Q q1 q2 q3 s hs => n5 Q q1 q2 q3 s hs

end AbsoluteGrothendieck.FrobeniusInertiaGalois
