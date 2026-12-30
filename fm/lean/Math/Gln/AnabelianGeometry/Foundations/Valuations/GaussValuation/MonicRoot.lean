import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.RootMembershipValuation

theorem mem_of_root {R E : Type} [CommRing R] [Field E] (W : ValuationSubring E) (f : R →+* E) (p : R[X])
    (hp : p.Monic) (hc : ∀ i, f (p.coeff i) ∈ W) (y : E) (hy : p.eval₂ f y = 0) : y ∈ W := by
  let q : W[X] := ∑ i ∈ Finset.range (p.natDegree + 1), monomial i ⟨f (p.coeff i), hc i⟩
  have hq : q.map (algebraMap W E) = p.map f := by
    ext i
    simp only [q, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, map_sum]
    by_cases hi : i < p.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr hi) h
    · rw [Finset.sum_eq_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      · intro b hb
        have : b ≠ i := by intro h; subst h; exact hi (Finset.mem_range.mp hb)
        simp [this]
  have hqm : q.Monic := by
    have h1 : (q.map (algebraMap W E)).Monic := by rw [hq]; exact hp.map f
    exact Polynomial.monic_of_injective Subtype.val_injective h1
  have hint : IsIntegral W y := by
    refine ⟨q, ?_, ?_⟩
    · exact hqm
    · rw [← Polynomial.eval_map, hq, Polynomial.eval_map]; exact hy
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hw]; exact w.2

end PadicSections.G.RootMembershipValuation
