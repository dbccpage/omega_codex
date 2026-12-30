import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.BoundedHolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.IwasawaFunctions
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂.HolExp
open Filter Topology Disc
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] {y : Chars p σ → ℂ_[p]} {f : ℕ → Chars p σ → ℂ_[p]}

theorem bd_vitali (m : ∀ n, f n ∈ bd p σ) {M : ℝ} (le : ∀ n ξ, ‖f n ξ‖ ≤ M) (h : ∀ ξ, Tendsto (f · ξ) atTop (𝓝 (y ξ))) : y ∈ bd p σ := by
  choose a b e using m
  simp only [e] at le h
  have l := fun n => norm_coeff_le (b n) (le n)
  have c : ∀ m, CauchySeq fun n => (a n).coeff m := fun m => Metric.cauchySeq_iff'.2 fun ε ε0 => by
    obtain ⟨I, _, χ, H⟩ := cauchy p ℂ_[p] m (M + M) (half_pos ε0).le (half_lt_self ε0)
    refine (eventually_atTop.1 (eventually_all.2 fun i => Metric.tendsto_nhds.1 (h (χ i)) (ε / 4) (by positivity))).imp fun N k n g => ?_
    rw [dist_eq_norm]
    refine H (a n - a N) (fun m => norm_sub_le_of_le (l n m) (l N m)) fun i => ?_
    rw [ev_sub (b n) (b N), ← dist_eq_norm]
    exact (dist_triangle_right _ _ (y (χ i))).trans (by linarith [k n g i, k N le_rfl i])
  choose A t using fun m => cauchySeq_tendsto_of_complete (c m)
  exact ⟨A, ⟨_, fun m => le_of_tendsto' (t m).norm (l · m)⟩, fun ξ => tendsto_nhds_unique (h ξ) (tendsto_ev (b := A) l t ξ)⟩

theorem bd_inv_of_lt (m : y ∈ bd p σ) (h : ∀ ξ, ‖1 - y ξ‖ < 1) : (∀ ξ, y ξ ≠ 0) ∧ (fun ξ => (y ξ)⁻¹) ∈ bd p σ :=
  ⟨fun ξ e => by simpa [e] using h ξ, bd_vitali (f := fun N ξ => ∑ i ∈ .range N, (1 - y ξ) ^ i) (fun N => bd_sum (pow_mem (sub_mem (one_mem _) m)))
    (fun _ ξ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h ξ).le)
    fun ξ => by simpa only [sub_sub_cancel] using (hasSum_geometric_of_norm_lt_one (h ξ)).tendsto_sum_nat⟩

theorem bd_of_iwasawa {y : Chars p σ → Qp p} (h : IsIwasawa y) : (fun ξ => toPadicComplex₂ (y ξ)) ∈ bd p σ := by
  obtain ⟨a, E, _, h, b, rfl⟩ := h
  refine ⟨a.map toPadicComplex₂, b.imp fun _ l m => (norm_toCp_eq _).trans_le (l m), fun ξ => ?_⟩
  beta_reduce
  rw [ev_eq, ev_eq, (TatePairingIwasawaCycle.summable_of_mem E h b ξ).map_tsum toPadicComplex₂ (continuous_algebraMap _ _)]
  simp only [mon, map_mul, map_prod, map_pow, MvPowerSeries.coeff_map, Algebra.algebraMap_self_apply]

theorem bd_value (v : σ → ℤ_[p]) : (fun ξ : Chars p σ => toPadicComplex₂ (ξ (.ofAdd v) : Qp p)) ∈ bd p σ :=
  bd_of_iwasawa (TatePairingIwasawaCycle.iwasawa_of_mem (E := ⊥) (TatePairingIwasawaCycle.char_mem v))

end ArtinSoluble.P.DeRhamPeriods₂.HolExp
