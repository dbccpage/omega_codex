import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c c' : AnnulusChart X} (M : CompletedChartRing c) (M' : CompletedChartRing c')
theorem re_e_le (W : c.Y) (a : M.A) : ‖M.e W a‖ ≤ ‖a‖ := (M.nm a _).1 le_rfl W
theorem re_e_cont (W : c.Y) : Continuous (M.e W) :=
  AddMonoidHomClass.continuous_of_bound (M.e W) 1 fun a => by rw [one_mul]; exact re_e_le M W a
theorem chartFunctions_subset_of_places_subset (i : c'.Y ⊆ c.Y) (o : c.UnramifiedElements ⊆ c'.UnramifiedElements) : c.Rb ⊆ c'.Rb := fun _ h => ⟨o h.1, h.2.imp fun _ b V m => b V (i m)⟩
theorem re_ex (i : c'.Y ⊆ c.Y) (o : c.UnramifiedElements ⊆ c'.UnramifiedElements) (a : M.A) : ∃ a', ∀ W : c'.Y, M'.e W a' = M.e ⟨W.1, i W.2⟩ a := by
  obtain ⟨x, hx, l⟩ := mem_closure_iff_seq_limit.1 (M.de a)
  choose f hf e using hx
  have v : ∀ n (W : c'.Y), M'.e W (M'.j (f n)) = M.e ⟨W.1, i W.2⟩ (x n) := fun n W => by
    rw [← e, M.ej _ (hf n), M'.ej _ (chartFunctions_subset_of_places_subset i o (hf n))]
  have cs : CauchySeq fun n => M'.j (f n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 l.cauchySeq ε hε).imp fun N h m hm n hn => lt_of_le_of_lt ?_ (h m hm n hn)
    rw [dist_eq_norm, dist_eq_norm]
    exact (M'.nm _ _).2 fun W => by rw [map_sub, v, v, ← map_sub]; exact re_e_le M _ _
  obtain ⟨a', h⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨a', fun W => tendsto_nhds_unique (((re_e_cont M' W).tendsto _).comp h) ?_⟩
  exact (((re_e_cont M ⟨W.1, i W.2⟩).tendsto _).comp l).congr fun n => (v n W).symm
theorem exists_chartRing_restriction (i : c'.Y ⊆ c.Y) (o : c.UnramifiedElements ⊆ c'.UnramifiedElements) : ∃ r : M.A →+* M'.A, ∀ W a, M'.e W (r a) = M.e ⟨W.1, i W.2⟩ a := by
  choose r h using re_ex M M' i o
  exact ⟨⟨⟨⟨r, M'.inj fun W => by simp only [h, map_one]⟩, fun a b => M'.inj fun W => by simp only [h, map_mul]⟩,
    M'.inj fun W => by simp only [h, map_zero], fun a b => M'.inj fun W => by simp only [h, map_add]⟩, fun W a => h a W⟩
variable {M M'} {i : c'.Y ⊆ c.Y} {r : M.A →+* M'.A} (h : ∀ W a, M'.e W (r a) = M.e ⟨W.1, i W.2⟩ a)
include h
theorem re_norm (a : M.A) : ‖r a‖ ≤ ‖a‖ := (M'.nm _ _).2 fun W => h W a ▸ re_e_le M _ a
theorem re_cont : Continuous r := AddMonoidHomClass.continuous_of_bound r 1 fun a => by rw [one_mul]; exact re_norm h a
theorem re_j (o : c.UnramifiedElements ⊆ c'.UnramifiedElements) {f : X.Ω} (hf : f ∈ c.Rb) : r (M.j f) = M'.j f := M'.inj fun W => by rw [h, M.ej _ hf, M'.ej _ (chartFunctions_subset_of_places_subset i o hf)]
theorem re_k (z : ℂ_[p]) : r (M.k z) = M'.k z := M'.inj fun W => by rw [h, M.ek, M'.ek]
theorem re_act {s : c.G} {s' : c'.G} (e : s'.1 = s.1) (a : M.A) : r (s • a) = s' • r a := M'.inj fun W => by
  have m := smul_mem_Y_of_mem_G s'⁻¹.2 W.2
  have q : W.1 = s'.1 • s'⁻¹.1 • W.1 := (smul_inv_smul s'.1 W.1).symm
  rw [h, M'.eq s' ⟨_, m⟩ W _ q, h, M.eq s ⟨_, i m⟩ ⟨W.1, i W.2⟩ a (e ▸ q), e]
theorem re_smul (q : ℚ_[p]) (a : M.A) : r (q • a) = q • r a :=
  (Padic.denseRange_ratCast p).induction_on q (isClosed_eq ((re_cont h).comp (continuous_id.smul continuous_const)) (continuous_id.smul continuous_const))
    fun x => map_ratCast_smul r ℚ_[p] ℚ_[p] x a
end
theorem re_res {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c c' : AnnulusChart X) (M : CompletedChartRing c) (M' : CompletedChartRing c') (i : c'.Y ⊆ c.Y) (o : c.UnramifiedElements ⊆ c'.UnramifiedElements) :
    ∃ r : M.A →+* M'.A, (∀ W a, M'.e W (r a) = M.e ⟨W.1, i W.2⟩ a) ∧ (∀ a, ‖r a‖ ≤ ‖a‖) ∧ (∀ f ∈ c.Rb, r (M.j f) = M'.j f) ∧ (∀ z, r (M.k z) = M'.k z) ∧
      (∀ (s : c.G) (s' : c'.G), s'.1 = s.1 → ∀ a, r (s • a) = s' • r a) ∧ ∀ (q : ℚ_[p]) a, r (q • a) = q • r a :=
  (exists_chartRing_restriction M M' i o).imp fun _ h => ⟨h, re_norm h, fun _ => re_j h o, re_k h, fun _ _ => re_act h, re_smul h⟩
end ProPGrothendieck.PadicSimpsonCocycles
