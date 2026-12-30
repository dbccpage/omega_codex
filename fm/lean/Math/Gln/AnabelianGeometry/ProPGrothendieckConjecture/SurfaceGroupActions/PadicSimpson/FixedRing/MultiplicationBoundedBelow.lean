import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (ev : PlaceValuesAndConjugacy) (gm : MaximumPrinciple₂) (hp : p ≠ 2) {f g : X.Ω}
theorem model_eval_map_eq_algebraMap_eval (M : CompletedChartRing c) (h : f ∈ c.Rb) (V : c.Y) : M.e V (M.j f) = algebraMap (Qb p) ℂ_[p] (X.ev V f) := M.ej f h V
theorem norm_algebraMap_padicComplex (a : Qb p) : ‖algebraMap (Qb p) ℂ_[p] a‖ = ‖a‖ := UniformSpace.Completion.norm_coe a
theorem mem_valuationSubring_of_mem_chart_ring (h : f ∈ c.Rb) {V : X.ValuationRings} (m : V ∈ c.Y) : f ∈ V := (h.2.choose_spec V m).1
theorem norm_model_map_le_iff (M : CompletedChartRing c) (h : f ∈ c.Rb) {r : ℝ} : ‖M.j f‖ ≤ r ↔ c.Bd f r := by
  rw [M.nm]
  exact ⟨fun k V m => ⟨mem_valuationSubring_of_mem_chart_ring h m, by simpa only [model_eval_map_eq_algebraMap_eval M h, norm_algebraMap_padicComplex] using k ⟨V, m⟩⟩, fun k V => by rw [model_eval_map_eq_algebraMap_eval M h, norm_algebraMap_padicComplex]; exact (k V V.2).2⟩
include ev hp
theorem model_map_mul (M : CompletedChartRing c) (h : f ∈ c.Rb) (k : g ∈ c.Rb) : M.j (f * g) = M.j f * M.j g := M.inj fun V => by
  rw [map_mul, model_eval_map_eq_algebraMap_eval M h, model_eval_map_eq_algebraMap_eval M k, model_eval_map_eq_algebraMap_eval M ((boundedUnramifiedSubring₂ c ev hp).mul_mem h k), place_ev_mul V.2.1 (mem_valuationSubring_of_mem_chart_ring h V.2) (mem_valuationSubring_of_mem_chart_ring k V.2), map_mul]
theorem model_map_sub (M : CompletedChartRing c) (h : f ∈ c.Rb) (k : g ∈ c.Rb) : M.j (f - g) = M.j f - M.j g := M.inj fun V => by
  rw [map_sub, model_eval_map_eq_algebraMap_eval M h, model_eval_map_eq_algebraMap_eval M k, model_eval_map_eq_algebraMap_eval M ((boundedUnramifiedSubring₂ c ev hp).sub_mem h k), place_ev_sub V.2.1 (mem_valuationSubring_of_mem_chart_ring h V.2) (mem_valuationSubring_of_mem_chart_ring k V.2), map_sub]
include gm
theorem finite_end_sizes (f : X.Ω) : {r | ∃ w, c.LiesOverEnd w ∧ w f = r}.Finite := by
  have k : ∀ ρ : NNReal, {r | ∃ w, c.LiesOverEnd w ∧ w (c.τ 0) = ρ ∧ w f = r}.Finite := fun ρ => by
    by_cases e : ∃ w, c.LiesOverEnd w ∧ w (c.τ 0) = ρ
    · obtain ⟨w, a, b⟩ := e
      refine ((finite_orbit_Fx_singleton ev hp c.tr f).image w).subset ?_
      rintro _ ⟨w', a', b', rfl⟩
      obtain ⟨s, hs, e⟩ := (gm p X hp c).2.2 w w' a a' (b.trans b'.symm)
      exact ⟨_, ⟨s, tower_H_le_G c (tower_Hg_le_H c hs), rfl⟩, (e f).symm⟩
    · exact Set.finite_empty.subset fun _ ⟨w, a, b, _⟩ => e ⟨w, a, b⟩
  refine ((k ‖(1 : Qb p)‖₊).union (k ‖c.ϖ‖₊)).subset ?_
  rintro _ ⟨w, a, rfl⟩
  obtain ⟨b, -, h, e⟩ := a.2
  have := e 0
  simp only [map_zero, sub_zero, nnnorm_zero, zero_le, max_eq_left] at this
  rcases h with rfl | rfl
  exacts [.inl ⟨w, a, this, rfl⟩, .inr ⟨w, a, this, rfl⟩]
theorem exists_bound_of_mul_bound (f0 : f ≠ 0) : ∃ C : NNReal, ∀ g (r : ℝ), (∀ V ∈ c.Y, g ∈ V) → c.Bd (f * g) r → c.Bd g (C * r) := by
  obtain ⟨C, hC⟩ := (finite_end_sizes (c := c) ev gm hp f⁻¹).bddAbove
  refine ⟨C, fun g r m h => ?_⟩
  lift r to NNReal using bas_Bd_nonneg ev hp h
  rw [← NNReal.coe_mul, ((gm p X hp c).1 _ _).1]
  refine ⟨m, fun w a => ?_⟩
  rw [← inv_mul_cancel_left₀ f0 g, map_mul]
  exact mul_le_mul' (hC ⟨w, a, rfl⟩) ((((gm p X hp c).1 _ _).1.1 h).2 w a)
theorem exists_norm_le_mul_norm_model_mul (M : CompletedChartRing c) (h : f ∈ c.Rb) (f0 : f ≠ 0) : ∃ C : NNReal, ∀ a : M.A, ‖a‖ ≤ C * ‖M.j f * a‖ := by
  obtain ⟨C, hC⟩ := exists_bound_of_mul_bound (c := c) ev gm hp f0
  refine ⟨C, fun a => M.de.induction (P := fun a => ‖a‖ ≤ C * ‖M.j f * a‖) ?_ (isClosed_le (by fun_prop) (by fun_prop)) a⟩
  rintro _ ⟨g, k, rfl⟩
  rw [← model_map_mul ev hp M h k, norm_model_map_le_iff M k]
  exact hC g _ (fun V => mem_valuationSubring_of_mem_chart_ring k) ((norm_model_map_le_iff M ((boundedUnramifiedSubring₂ c ev hp).mul_mem h k)).1 le_rfl)
theorem isClosed_setOf_chartElement_dvd (M : CompletedChartRing c) (h : f ∈ c.Rb) (f0 : f ≠ 0) : IsClosed {a : M.A | M.j f ∣ a} := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_model_mul ev gm hp M h f0
  have := (AddMonoidHomClass.antilipschitz_of_bound (AddMonoidHom.mulLeft (M.j f)) hC).isClosed_range
    (uniformContinuous_addMonoidHom_of_continuous (continuous_const_mul _))
  convert this using 1
  ext a
  exact exists_congr fun _ => eq_comm
end
theorem exists_norm_le_mul_norm_chartElement_mul : W0 → ForAllCharts₂ fun _ _ _ c => ∀ M : CompletedChartRing c, ∀ f ∈ c.Rb, f ≠ 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ a : M.A, ‖a‖ ≤ C * ‖M.j f * a‖ := fun w _ _ _ hp _ M _ h f0 =>
  (exists_norm_le_mul_norm_model_mul w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.1 hp M h f0).elim fun C k => ⟨C, C.2, k⟩
end ProPGrothendieck.PadicSimpsonCocycles
