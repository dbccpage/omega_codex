import Gln.ForMathlib.Field.Automorphism.Steinitz
import Gln.ForMathlib.Field.Transcendence.Basis
later_mathlib

open Cardinal IntermediateField MvPolynomial Set

universe u

theorem eventually_map_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]
    {a : R} (ne : a ≠ 0) :
    ∀ᶠ p in Filter.atTop, ∀ (κ : Type) [CommRing κ] [CharP κ p] (ψ : R →+* κ), ψ a ≠ 0 := by
  obtain ⟨n, n_ne, dvd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  filter_upwards [Filter.eventually_gt_atTop n.natAbs] with p lt κ _ _ ψ zero
  have p_dvd : (p : ℤ) ∣ n := by simpa [zero, CharP.intCast_eq_zero_iff κ p] using map_dvd ψ dvd
  exact n_ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs p_dvd lt)

theorem IsAlgClosed.exists_comp_eq_of_injective {A L : Type*} (R : Type*) [CommRing A]
    [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R] [Algebra.IsAlgebraic A R] [Field L]
    [IsAlgClosed L] {f : A →+* L} (injective : Function.Injective f) :
    ∃ ι : R →+* L, ι.comp (algebraMap A R) = f := by
  let := f.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective A L).2 injective
  have := injective.isDomain
  exact ⟨_, (lift : R →ₐ[A] L).comp_algebraMap⟩

theorem IsAlgClosed.exists_ringHom_extend_of_isIntegral {A B E : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] [Field E] [IsAlgClosed E] (f : A →+* E) {I : Ideal B}
    (hI : I.under A ≤ RingHom.ker f) :
    ∃ g : B →+* E, g.comp (algebraMap A B) = f ∧ I ≤ RingHom.ker g := by
  have := RingHom.ker_isPrime f
  obtain ⟨Q, hIQ, prime, under_eq⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) I hI
  have : Algebra.IsAlgebraic (A ⧸ Q.under A) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  obtain ⟨g, hg⟩ := exists_comp_eq_of_injective (B ⧸ Q)
    (RingHom.lift_injective_of_ker_le_ideal (Q.under A) under_eq.le under_eq.ge)
  exact ⟨g.comp (Ideal.Quotient.mk Q), RingHom.ext fun a ↦ congr($hg (Ideal.Quotient.mk _ a)),
    fun b hb ↦ by simp [Ideal.Quotient.eq_zero_iff_mem.2 (hIQ hb)]⟩

theorem AlgebraicIndependent.exists_algHom_adjoin {k K L ι : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] {x : ι → K} {y : ι → L} (hx : AlgebraicIndependent k x)
    (hy : AlgebraicIndependent k y) :
    ∃ φ : adjoin k (range x) →ₐ[k] L, ∀ i, φ ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = y i :=
  have generator (i) : hx.aevalEquivField.symm ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ =
      algebraMap (MvPolynomial ι k) _ (X i) :=
    hx.aevalEquivField.symm_apply_eq.2 (Subtype.ext (by simp))
  ⟨(IsFractionRing.liftAlgHom hy).comp hx.aevalEquivField.symm.toAlgHom, fun i ↦
    (congrArg _ (generator i)).trans ((IsFractionRing.lift_algebraMap hy _).trans (aeval_X y i))⟩

theorem IsTranscendenceBasis.exists_algHom_comp_eq {k K Ω ι : Type*} [Field k] [CommRing K]
    [IsDomain K] [Field Ω] [IsAlgClosed Ω] [Algebra k K] [Algebra k Ω] {z : ι → K}
    (hz : IsTranscendenceBasis k z) {x : ι → Ω} (hx : AlgebraicIndependent k x) :
    ∃ j : K →ₐ[k] Ω, j ∘ z = x := by
  have := hz.isAlgebraic
  let e := hz.1.aevalEquiv
  obtain ⟨j, hj⟩ :=
    IsAlgClosed.exists_comp_eq_of_injective K (f := ((aeval x).comp e.symm.toAlgHom).toRingHom)
    (Function.Injective.comp (g := aeval x) hx e.symm.injective)
  have value (P : MvPolynomial ι k) : j (aeval z P) = aeval x P := by
    simpa [e] using congr($hj (e P))
  exact ⟨⟨j, fun c ↦ by simpa using value (C c)⟩, _root_.funext fun i ↦ by simpa using value (X i)⟩

theorem nonempty_algHom_of_trdeg_le {K L M : Type u} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra K M] [IsAlgClosed L] (le : Algebra.trdeg K M ≤ Algebra.trdeg K L) :
    Nonempty (M →ₐ[K] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K M
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K L
  obtain ⟨e⟩ : #s ≤ #t := by rwa [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg]
  exact (hs.exists_algHom_comp_eq (ht.1.comp e e.injective)).nonempty

abbrev UniversalDomain (K : Type u) [Field K] : Type u :=
  AlgebraicClosure (FractionRing (MvPolynomial ℕ K))
