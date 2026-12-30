import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FixedElementsStatement

noncomputable section

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

open GenusZeroPrimeToP Polynomial

theorem geometricFixedHasPowerInCompositum_holds : GeometricFixedHasPowerInCompositum := by
  intro p hp ka' K _ _ _ _ _ _ r hr
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka' K).injective p
  haveI : CharP (ConstantFieldCompositum₃ ka' K) p := charP_of_injective_algebraMap (algebraMap K (ConstantFieldCompositum₃ ka' K)).injective p
  haveI : ExpChar (ConstantFieldCompositum₃ ka' K) p := ExpChar.prime hp
  have hk : ∀ z ∈ HE.kSet (K := K) p, z ∈ ConstantFieldCompositum₃ ka' K := by
    rintro z ⟨m, hm, hz⟩
    have := Fintype.ofFinite ka'
    obtain ⟨f, -, hf⟩ := FiniteField.card ka' p
    apply IntermediateField.subset_adjoin
    refine ⟨m, hm, ?_⟩
    have hzk : ∀ k : ℕ, z ^ (p ^ (m * k)) = z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hz]
    have he : (Nat.card ka') ^ m = p ^ (m * (f : ℕ)) := by
      rw [Nat.card_eq_fintype_card, hf, ← pow_mul, mul_comm]
    rw [he, hzk]
  have hfix : ∀ σ : AlgebraicClosure K ≃ₐ[ConstantFieldCompositum₃ ka' K] AlgebraicClosure K, σ r = r := by
    intro σ
    have h := hr (σ.restrictScalars K) (fun z hz => by
      have := σ.commutes ⟨z, hk z hz⟩
      simpa using this)
    simpa using h
  have hint : IsIntegral (ConstantFieldCompositum₃ ka' K) r := Algebra.IsIntegral.isIntegral r
  have hsep : (minpoly (ConstantFieldCompositum₃ ka' K) r).natSepDegree = 1 := by
    classical
    rw [natSepDegree_eq_of_isAlgClosed (E := AlgebraicClosure K), Finset.card_eq_one]
    refine ⟨r, ?_⟩
    ext t
    simp only [Multiset.mem_toFinset, Finset.mem_singleton]
    rw [mem_aroots]
    constructor
    · rintro ⟨-, ht⟩
      have hmt : minpoly (ConstantFieldCompositum₃ ka' K) t = minpoly (ConstantFieldCompositum₃ ka' K) r :=
        (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) ht (minpoly.monic hint)).symm
      obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit _).1 hmt
      rw [← hσ]
      exact hfix σ
    · rintro rfl
      exact ⟨minpoly.ne_zero hint, minpoly.aeval _ _⟩
  obtain ⟨N, e, he⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem p).1 hsep
  exact ⟨N, he ▸ e.2⟩

end CrossedMapsToPoints
end G
end PadicSections
