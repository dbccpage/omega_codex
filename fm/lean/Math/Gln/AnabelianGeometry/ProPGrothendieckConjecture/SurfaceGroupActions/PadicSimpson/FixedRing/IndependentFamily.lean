import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem exists_linearIndependent_combination {K C : Type*} [Field K] [AddCommGroup C] [Module K C] {ι : Type*} [Finite ι] (u : ι → C) :
    ∃ (n : ℕ) (u' : Fin n → C) (A : ι → Fin n → K), LinearIndependent K u' ∧ ∀ k, u k = ∑ j, A k j • u' j := by
  have : Module.Finite K (Submodule.span K (Set.range u)) := Module.Finite.span_of_finite K (Set.finite_range u)
  let b := Module.finBasis K (Submodule.span K (Set.range u))
  refine ⟨_, fun j => b j, fun k j => b.repr ⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩ j, b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _), fun k => ?_⟩
  have e := congrArg Subtype.val (b.sum_repr ⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩).symm
  rwa [Submodule.coe_sum] at e
theorem exists_independent_sum_algebraMap_eq {K C : Type*} [Field K] [CommRing C] [Algebra K C] {ι : Type*} [Fintype ι] (u : ι → C) :
    ∃ (n : ℕ) (u' : Fin n → C) (A : ι → Fin n → K), (∀ x : Fin n → K, ∑ j, u' j * algebraMap K C (x j) = 0 → ∀ j, x j = 0) ∧
      ∀ x : ι → K, ∑ k, u k * algebraMap K C (x k) = ∑ j, u' j * algebraMap K C (∑ k, A k j * x k) := by
  obtain ⟨n, u', A, h, e⟩ := exists_linearIndependent_combination (K := K) u
  refine ⟨n, u', A, fun x z => Fintype.linearIndependent_iff.1 h x (by simpa only [Algebra.smul_def, mul_comm] using z), fun x => ?_⟩
  simp only [e, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end ProPGrothendieck.PadicSimpsonCocycles
