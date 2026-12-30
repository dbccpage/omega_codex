import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.FrobeniusLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.FrobeniusPowers

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField

theorem padicAlgCl_norm_p_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(p : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  rw [h]; exact Padic.norm_p_lt_one

theorem prime_dvd_absNorm_of_mem {L : Type} [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 L))
    (hQ : Q.IsPrime) (h : (p : 𝓞 L) ∈ Q) : p ∣ Ideal.absNorm Q := by
  have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem Q).2 h)
  rw [Ideal.absNorm_span_natCast] at h1
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 h1
  rw [hi]
  refine dvd_pow_self p fun h0 => hQ.ne_top ?_
  rw [h0, pow_zero] at hi
  exact Ideal.absNorm_eq_one_iff.1 hi

theorem inertia_fixes_finite_galois_of_not_mem (K A : Type) [Field K] [NumberField K] [Field A] [Algebra K A] [IsAlgClosure K A]
    (N : IntermediateField K A) [FiniteDimensional K N] [IsGalois K N] :
    ∃ R : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime] (j : A →+* PadicAlgCl p) (σ : A ≃ₐ[K] A), p ∉ R → actsAsResiduePow 1 j σ →
      ∀ z ∈ N, σ z = z := by
  have : NumberField N := NumberField.of_module_finite K N
  obtain ⟨B, hB, hb⟩ := AbsoluteGrothendieck.GenusZeroProLGluing.co_bad (k := K) (L := N)
  refine ⟨hB.toFinset, fun p hp j σ hR hσ z hz => ?_⟩
  obtain ⟨Q, q1, -, q3, q4, q5⟩ := placeRestrictsToPrime_holds K A (PadicAlgCl p) p hp.out (padicAlgCl_norm_p_lt_one p) j N
  have e : ∀ x : N, ((σ.restrictNormal N x : N) : A) = σ x := fun x => σ.restrictNormal_commutes N x
  have h1 : σ.restrictNormal N = 1 := by
    refine hb Q p _ (prime_dvd_absNorm_of_mem hp.out Q q1 q3) (fun h => hR (hB.mem_toFinset.2 h)) fun a => (q5 _).2 ?_
    have h2 := hσ _ (q4 a)
    rw [pow_one, ← e] at h2
    exact h2
  have h3 := e ⟨z, hz⟩
  rw [h1] at h3
  exact h3.symm

end AbsoluteGrothendieck.FrobeniusInertiaGalois
