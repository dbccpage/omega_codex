import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.PowerBasisCoordinates

namespace MumfordTateTateForms.LU
theorem exists_ringHom_lying_over_vanishing {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] (e : R →+* ℂ) (f : S) (h : ∀ r a, a * f = algebraMap R S r → e r = 0) :
    ∃ φ : S →+* ℂ, φ f = 0 ∧ ∀ r, φ (algebraMap R S r) = e r := by
  haveI := RingHom.ker_isPrime e
  obtain ⟨Q, l, p, q⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker e) (Ideal.span {f}) fun r m =>
    let ⟨a, b⟩ := Ideal.mem_span_singleton'.1 m; h r a b
  haveI : Q.LiesOver (RingHom.ker e) := ⟨q.symm⟩
  obtain ⟨φ, -, k⟩ := MumfordTateTateForms.LG.exists_injective_extension_of_isAlgebraic (T := S ⧸ Q) (RingHom.kerLift e) e.kerLift_injective
  exact ⟨φ.comp (Ideal.Quotient.mk Q), (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 (l (Ideal.mem_span_singleton_self f)))).trans φ.map_zero,
    fun r => k (Ideal.Quotient.mk _ r)⟩
theorem exists_ringHom_lying_over_subring {F : Type} [CommRing F] (R S : Subring F) (e : F →+* ℂ) (f : S) (hi : ∀ x ∈ S, IsIntegral R x)
    (h : ∀ r ∈ R, ∀ a ∈ Subring.closure (R ∪ S : Set F), a * f.1 = r → e r = 0) : ∃ φ : S →+* ℂ, φ f = 0 ∧ ∀ x : S, x.1 ∈ R → φ x = e x := by
  have a : ∀ x ∈ Algebra.adjoin R (S : Set F), x ∈ Subring.closure (R ∪ S : Set F) := fun x m => by simpa [Algebra.algebraMap_ofSubring] using Algebra.mem_adjoin_iff.1 m
  haveI := Algebra.IsIntegral.adjoin hi
  obtain ⟨φ, p, q⟩ := exists_ringHom_lying_over_vanishing (S := Algebra.adjoin R (S : Set F)) (e.comp R.subtype) ⟨f, Algebra.subset_adjoin f.2⟩ fun r x b => h r r.2 x (a x x.2) (congrArg Subtype.val b)
  exact ⟨φ.comp (S.subtype.codRestrict _ fun x => Algebra.subset_adjoin x.2), p, fun x m => q ⟨x, m⟩⟩
end MumfordTateTateForms.LU
