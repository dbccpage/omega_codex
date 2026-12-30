import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.IntegralityStatement

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
noncomputable section

theorem minpoly_coeff_mem_valuationSubring {A K F : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field F] [Algebra K F] [Algebra A F] [IsScalarTower A K F] (O : ValuationSubring F)
    {N : ℕ} (u : Fin N → F) (hu : ∀ i : Fin N, u i ∈ O)
    (hs : ∀ f ∈ O, ∃ g : Fin N → K, (∀ i : Fin N, algebraMap K F (g i) ∈ O) ∧
      f = ∑ i : Fin N, algebraMap K F (g i) * u i)
    {φ : F} (hφ : φ ∈ O) (hi : IsIntegral A φ) (n : ℕ) : algebraMap A F ((minpoly A φ).coeff n) ∈ O := by
  let G : ValuationSubring K := O.comap (algebraMap K F)
  let _ : Algebra G F := ((algebraMap K F).comp (algebraMap G K)).toAlgebra
  have : IsScalarTower G K F := IsScalarTower.of_algebraMap_eq' rfl
  have hG : ∀ g : G, algebraMap G F g ∈ O := fun g => g.2
  let S : Subalgebra G F := { O.toSubring with algebraMap_mem' := hG }
  have hS : S.toSubmodule.FG := by
    refine Submodule.fg_def.2 ⟨Set.range u, Set.finite_range u, le_antisymm ?_ fun f hf => ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hu i
    · obtain ⟨g, hg, rfl⟩ := hs f hf
      refine Submodule.sum_mem _ fun i _ => ?_
      have e : algebraMap K F (g i) * u i = (⟨g i, hg i⟩ : G) • u i := rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : IsIntegral G φ := IsIntegral.of_mem_of_fg S hS φ hφ
  have h2 := minpoly.isIntegrallyClosed_eq_field_fractions' K h1
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hi] at h2
  have h3 := congrArg (fun p : K[X] => algebraMap K F (p.coeff n)) h2
  simp only [coeff_map] at h3
  rw [IsScalarTower.algebraMap_apply A K F, h3]
  exact hG _

theorem linearIndependent_pow_of_transcendental₁₁ {K F : Type} [Field K] [Field F] [Algebra K F] {s : F} (h : Transcendental K s) :
    LinearIndependent K fun n : ℕ => s ^ n := by
  rw [linearIndependent_iff']
  intro t g hg i hi
  have h1 : (∑ j ∈ t, monomial j (g j) : K[X]) = 0 := by
    refine (transcendental_iff.1 h) _ ?_
    rw [← hg, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [aeval_monomial, Algebra.smul_def]
  have h2 := congrArg (fun p : K[X] => p.coeff i) h1
  simpa [finset_sum_coeff, coeff_monomial, hi] using h2

theorem aeval_mem_valuationSubring_of_coeff_mem {K F : Type} [Field K] [Field F] [Algebra K F] (O : ValuationSubring F) {s : F} (hs : s ∈ O)
    {q : K[X]} (h : ∀ j : ℕ, algebraMap K F (q.coeff j) ∈ O) : aeval s q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => by rw [Algebra.smul_def]; exact mul_mem (h j) (pow_mem hs j)

theorem sum_aeval_mul_eq_sum_coeff_smul_pow_mul {K F : Type} [Field K] [Field F] [Algebra K F] (s : F) {N : ℕ} (u : Fin N → F) (q : Fin N → K[X]) :
    ∃ M : ℕ, (∀ i : Fin N, (q i).natDegree < M) ∧ ∑ i : Fin N, aeval s (q i) * u i =
      ∑ p ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin N)), (q p.2).coeff p.1 • (s ^ p.1 * u p.2) := by
  have h : ∀ i : Fin N, (q i).natDegree < (∑ i : Fin N, (q i).natDegree) + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i : Fin N => (q i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  refine ⟨_, h, ?_⟩
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_eq_sum_range' (h i), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _

end
end AbsoluteGrothendieck.ReductionOfPlaces
