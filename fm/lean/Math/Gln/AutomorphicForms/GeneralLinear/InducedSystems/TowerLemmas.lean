import Gln.AutomorphicForms.GeneralLinear.InducedSystems.TowerStatements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSystemsInTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.TowerSystems

section
variable {k M K : Type} [Field k] [NumberField k] [Field M] [NumberField M] [Field K] [NumberField K] [Algebra k M]
  [Algebra M K] [Algebra k K] [IsScalarTower k M K]

theorem part1 (w : Pl K) : (w.under (𝓞 M)).under (𝓞 k) = w.under (𝓞 k) ∧
    fd k w = fd k (w.under (𝓞 M)) * fd M w ∧ ed k w = ed k (w.under (𝓞 M)) * ed M w := by
  refine ⟨?_, Ideal.inertiaDeg_tower (R := 𝓞 k) (S := 𝓞 M) (T := 𝓞 K) (w.asIdeal.under (𝓞 M)) w.asIdeal,
    Ideal.ramificationIdx_tower (R := 𝓞 k) (S := 𝓞 M) (T := 𝓞 K) (w.asIdeal.under (𝓞 M)) w.asIdeal⟩
  apply HeightOneSpectrum.ext
  exact Ideal.under_under (A := 𝓞 k) (B := 𝓞 M) w.asIdeal

theorem part2 (a : Sys k) : res K (res M a) = res K a := by
  funext w
  obtain ⟨h1, h2, -⟩ := part1 (k := k) (M := M) w
  simp only [res]
  rw [Multiset.map_map, h1]
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp]
  change (z ^ fd k (w.under (𝓞 M))) ^ fd M w = z ^ fd k w
  rw [h2, pow_mul]

end

lemma finset_sum_bind {ι : Type*} (s : Finset ι) (m : ι → Multiset ℂ) (f : ℂ → Multiset ℂ) :
    (∑ i ∈ s, m i).bind f = ∑ i ∈ s, (m i).bind f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

end GeneralLinearForms.Proofs₂.InducedSystemsInTowers
