import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Cauchy

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sub_mem_span_pow_of_succ_sub_mem (u : ℕ → ℤ_[p]) (hu : ∀ ν, u (ν + 1) - u ν ∈ Ideal.span {(p : ℤ_[p]) ^ ν}) (ν m : ℕ)
    (h : ν ≤ m) : u m - u ν ∈ Ideal.span {(p : ℤ_[p]) ^ ν} := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have e : u (m + 1) - u ν = (u (m + 1) - u m) + (u m - u ν) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hm) (hu m)) ih

theorem exists_limit_sub_mem_span_pow (u : ℕ → ℤ_[p]) (hu : ∀ ν, u (ν + 1) - u ν ∈ Ideal.span {(p : ℤ_[p]) ^ ν}) :
    ∃ L : ℤ_[p], ∀ ν, L - u ν ∈ Ideal.span {(p : ℤ_[p]) ^ ν} := by
  have hn : ∀ ν m, ν ≤ m → ‖u m - u ν‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := fun ν m h =>
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (sub_mem_span_pow_of_succ_sub_mem u hu ν m h)
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p))
    refine ⟨N, fun n hn' => ?_⟩
    rw [dist_eq_norm]
    calc ‖u n - u N‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := hn N n hn'
      _ = ((p : ℝ)⁻¹) ^ N := by rw [zpow_neg, zpow_natCast, inv_pow]
      _ < ε := hN
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun ν => (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 ?_⟩
  have ht : Filter.Tendsto (fun m => ‖u m - u ν‖) Filter.atTop (nhds ‖L - u ν‖) :=
    (hL.sub_const (u ν)).norm
  exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨ν, fun m hm => hn ν m hm⟩)

theorem val_toZModPow_sub_mem_span_pow (ν : ℕ) (a : ℤ_[p]) :
    (((PadicInt.toZModPow ν a).val : ℕ) : ℤ_[p]) - a ∈ Ideal.span {(p : ℤ_[p]) ^ ν} := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
