import Gln.AutomorphicForms.GeneralLinear.InducedSystems.TowerLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSystemsInTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.TowerSystems

theorem main : NumberFieldPlaces.St_up → TowerEulerPolynomialRules → St_fib → TowerTransitivity₂ := by
  intro hup heu exists_place_above₆ k M K _ _ _ _ _ _ _ _ _ _
  refine ⟨fun w => part1 w, fun a => part2 a, fun c => ?_⟩
  funext v
  obtain ⟨TK, hTK, -, -, hK⟩ := exists_place_above₆ k K v
  obtain ⟨TM, hTM, -, -, hM⟩ := exists_place_above₆ k M v
  choose Tu hTu _ _ hU using fun u : Pl M => exists_place_above₆ M K u
  rw [hM, hK]
  have step : ∀ u ∈ TM, (ind M c u).bind (Polynomial.nthRoots (fd k u)) =
      ∑ w ∈ TK with w.under (𝓞 M) = u, (c w).bind (Polynomial.nthRoots (fd k w)) := by
    intro u hu
    rw [hU u c, finset_sum_bind]
    have hset : Tu u = TK.filter (fun w => w.under (𝓞 M) = u) := by
      ext w
      rw [Finset.mem_filter, hTu u w, hTK w]
      constructor
      · intro h
        refine ⟨?_, h⟩
        rw [← (part1 (k := k) (M := M) w).1, h]
        exact (hTM u).1 hu
      · exact fun h => h.2
    rw [hset]
    apply Finset.sum_congr rfl
    intro w hw
    have hwu := (Finset.mem_filter.1 hw).2
    rw [Multiset.bind_assoc]
    apply Multiset.bind_congr
    intro z _
    rw [heu.tower z _ _ ((hup M K).2.2 w).1 ((hup k M).2.2 u).1, ← hwu, ← (part1 (k := k) (M := M) w).2.1]
  rw [Finset.sum_congr rfl step]
  refine Finset.sum_fiberwise_of_maps_to (fun w hw => ?_) _
  rw [hTM, (part1 (k := k) (M := M) w).1]
  exact (hTK w).1 hw

end GeneralLinearForms.Proofs₂.InducedSystemsInTowers
