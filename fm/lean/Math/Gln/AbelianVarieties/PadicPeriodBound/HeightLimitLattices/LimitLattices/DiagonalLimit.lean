import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.Quotient

open Filter Topology
noncomputable section
namespace HeightLimitLattices
open AbcFoundations

theorem diag_tendsto (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (p : ℕ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ j in (U : Filter ℕ), p n j) (f : ℕ → ℕ → ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hf : ∀ i n, Tendsto (f i n) U (𝓝 (c i n))) :
    ∃ m : ℕ → ℕ, Tendsto m U atTop ∧ (∀ᶠ j in (U : Filter ℕ), p (m j) j) ∧
      ∀ i, Tendsto (fun j => f i (m j) j - c i (m j)) U (𝓝 0) := by
  obtain ⟨m, hm, h⟩ := exists_diag U hU
    (fun n j => p n j ∧ ∀ i ∈ Finset.range (n + 1), dist (f i n j) (c i n) < 1 / ((n : ℝ) + 1)) fun n =>
      (hp n).and ((eventually_all_finset _).2 fun i _ => Metric.tendsto_nhds.1 (hf i n) _ (by positivity))
  refine ⟨m, hm, h.mono fun j hj => (hj _ le_rfl).1, fun i => ?_⟩
  refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
  filter_upwards [h, hm.eventually_ge_atTop i] with j hj hi
  exact ((hj _ le_rfl).2 i (Finset.mem_range.2 (by omega))).le

end HeightLimitLattices
